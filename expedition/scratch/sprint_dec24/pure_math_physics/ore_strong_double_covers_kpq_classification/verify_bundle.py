"""Check the sealed sources, exact arithmetic, live evidence, and replay parity."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


PRIMARY = "verify_ore_double_covers.py"
ORACLE = "independent_oracle.py"
AUDIT = "mutate_ore_double_covers.py"
HERE = "verify_bundle.py"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
SOURCES = (PRIMARY, ORACLE, AUDIT, HERE)
INVENTORY = set(SOURCES) | {"README.md", "MANUSCRIPT.md", CERTIFICATE, RECEIPT, MANIFEST}
MODES = (("isolated", ("-I", "-B")),
         ("optimized", ("-I", "-O", "-B")),
         ("warnings_as_errors", ("-I", "-B", "-W", "error")))

IMPORTS = {
    "argparse", "ast", "hashlib", "json", "os", "stat", "subprocess", "sys", "tempfile",
}
FROM_IMPORTS = {
    "collections": {"Counter"}, "concurrent.futures": {"ThreadPoolExecutor"},
    "fractions": {"Fraction"}, "itertools": {"combinations", "product"}, "pathlib": {"Path"},
}
MODULE_ATTRIBUTES = {
    "argparse": {"ArgumentParser", "SUPPRESS"},
    "hashlib": {"sha256"},
    "json": {"loads", "dumps", "JSONDecodeError"},
    "os": {"environ", "fsdecode", "lstat", "symlink",
           "O_APPEND", "O_CREAT", "O_RDWR", "O_TRUNC", "O_WRONLY"},
    "stat": {"S_ISDIR", "S_ISREG", "S_ISLNK"},
    "subprocess": {"run", "TimeoutExpired"},
    "sys": {"addaudithook", "executable", "exit", "flags", "stderr", "stdout", "warnoptions"},
    "tempfile": {"TemporaryDirectory"},
}
PROHIBITED = {
    "float", "complex", "round", "Decimal", "p" + "ow", "truediv", "true_divide",
    "eval", "exec", "getattr", "setattr", "delattr", "__import__", "compile", "breakpoint",
    "globals", "locals", "vars", "dir", "from_float", "getmtime", "getatime", "getctime",
    "st_atime", "st_mtime", "st_ctime", "st_birthtime", "timestamp", "total_seconds",
    "literal_eval", "JSONDecoder",
}


class GuardReject(Exception):
    pass


class ChildReject(Exception):
    pass


def require(condition, message):
    if not condition:
        raise GuardReject(message)


def walk(path, directory):
    absolute = Path.cwd().joinpath(path)
    current = Path(absolute.anchor)
    for position, component in enumerate(absolute.parts[1:], 2):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        expected = stat.S_ISDIR if directory or position < len(absolute.parts) else stat.S_ISREG
        require(not stat.S_ISLNK(mode) and expected(mode), "invalid bundle path component")
    return absolute


def guarded_root(argument):
    try:
        root = walk(argument, True).resolve(strict=True)
        for variable in ("TMPDIR", "TEMP", "TMP"):
            value = os.environ.get(variable)
            if value:
                require(not Path(value).resolve().is_relative_to(root),
                        f"{variable} points inside the bundle")
        temporary_base(root)
        for name in sorted(INVENTORY):
            walk(root.joinpath(name), False)
        require({item.name for item in root.iterdir()} == INVENTORY, "bundle inventory differs")
        return root
    except (OSError, RuntimeError) as issue:
        raise GuardReject("inaccessible bundle path") from issue


def temporary_base(root):
    chosen = next((os.environ[key] for key in ("TMPDIR", "TEMP", "TMP") if os.environ.get(key)),
                  "/tmp")
    base = Path(chosen).resolve()
    require(not base.is_relative_to(root), "temporary workspace points inside the bundle")
    return base


def read_text(data):
    try:
        return data.decode("utf-8", errors="strict")
    except UnicodeError as issue:
        raise GuardReject("invalid UTF-8 in bundle data") from issue


def hygiene(data):
    body = read_text(data)
    fragments = ("/" + "home/", "/" + "Users/", "/" + "root/", "\\" + "Users\\")
    require(not any(fragment in body for fragment in fragments), "host home path")
    require(all((ord(c) >= 32 or c in "\n\t") and not 127 <= ord(c) <= 159 and
                ord(c) != 65279 for c in body), "control character or byte order mark")
    return body


def reject_float(token):
    raise GuardReject("JSON numbers must be exact integers")


def parse_document(data):
    try:
        return json.loads(read_text(data), parse_float=reject_float, parse_constant=reject_float)
    except (json.JSONDecodeError, ValueError, RecursionError) as issue:
        raise GuardReject("invalid JSON document") from issue


def scan_source(source, label):
    try:
        tree = ast.parse(source, filename=label)
    except SyntaxError as issue:
        raise GuardReject(f"invalid source syntax in {label}") from issue
    nodes = list(ast.walk(tree))
    decoder_members = set()
    module_references = {node.value for node in nodes if isinstance(node, ast.Attribute)
                         and isinstance(node.value, ast.Name) and node.value.id == "json"}
    decoder_callbacks = set()
    for node in nodes:
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "json" and node.func.attr == "loads"):
            callbacks = {item.arg: item.value for item in node.keywords}
            require(callbacks.keys() <= {"parse_float", "parse_constant", "object_pairs_hook"}
                    and len(node.args) == 1 and not isinstance(node.args[0], ast.Starred),
                    f"{label} JSON decoder argument forwarding")
            for option in ("parse_float", "parse_constant"):
                value = callbacks.get(option)
                require(isinstance(value, ast.Name) and value.id == "reject_float",
                        f"{label} JSON decoder requires {option}=reject_float")
                decoder_callbacks.add(value)
            decoder_members.add(node.func)
    if decoder_members:
        functions = [node for node in tree.body if isinstance(node, ast.FunctionDef)
                     and node.name == "reject_float"]
        require(len(functions) == 1 and not functions[0].decorator_list and
                len(functions[0].body) == 1 and isinstance(functions[0].body[0], ast.Raise)
                and functions[0].body[0].exc is not None,
                f"{label} JSON callback must directly raise")

    exact_ops = (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.LShift,
                 ast.RShift, ast.BitOr, ast.BitXor, ast.BitAnd)
    for node in nodes:
        if isinstance(node, ast.Import):
            require(all(alias.name in IMPORTS and alias.asname is None for alias in node.names),
                    f"{label} unsupported import or module alias")
        elif isinstance(node, ast.ImportFrom):
            members = FROM_IMPORTS.get(node.module, set())
            require(node.level == 0 and all(alias.name in members and alias.asname is None
                                            for alias in node.names),
                    f"{label} unsupported imported member or alias")
        elif isinstance(node, ast.Constant):
            require(type(node.value) in (int, bool, str, bytes, type(None), type(Ellipsis)),
                    f"{label} inexact literal")
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            require(isinstance(node.op, exact_ops), f"{label} unsupported arithmetic operator")
        elif isinstance(node, ast.Assert):
            raise GuardReject(f"{label} assertion can disappear under optimization")
        elif isinstance(node, ast.Name):
            require(node.id not in PROHIBITED, f"{label} forbidden name {node.id}")
            require(not node.id.startswith("__") or node.id in ("__name__", "__doc__", "__file__"),
                    f"{label} forbidden special name")
            require(node.id != "reject_float" or node in decoder_callbacks,
                    f"{label} JSON rejection callback alias or replacement")
            require(node.id != "json" or node in module_references,
                    f"{label} JSON module replacement")
        elif isinstance(node, ast.arg):
            require(node.arg not in {"json", "reject_float"} | PROHIBITED,
                    f"{label} forbidden argument binding")
        elif isinstance(node, ast.Attribute):
            require(node.attr not in PROHIBITED and not node.attr.startswith("__"),
                    f"{label} forbidden attribute {node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id in MODULE_ATTRIBUTES:
                require(node.attr in MODULE_ATTRIBUTES[node.value.id],
                        f"{label} forbidden module member {node.attr}")
            if node.attr == "loads":
                require(node in decoder_members, f"{label} aliased JSON decoder")
            if isinstance(node.value, ast.Name) and node.value.id == "json":
                require(isinstance(node.ctx, ast.Load), f"{label} replaced JSON member")


def rejected(function, *args):
    try:
        function(*args)
    except GuardReject:
        return
    raise GuardReject("negative control unexpectedly accepted")


def scan_controls():
    callback = 'def reject_float(token):\n    raise ValueError("bad number")\n'
    good_load = 'json.loads("1", parse_float=reject_float, parse_constant=reject_float)'
    snippets = {
        "decimal literal": "x = 0.5",
        "complex literal": "x = 1j",
        "true division": "x = 3 / 2",
        "in-place true division": "x = 3; x /= 2",
        "exponentiation": "x = 2 *" + "* 3",
        "in-place exponentiation": "x = 2; x *" + "*= 3",
        "exponentiation builtin": "x = p" + "ow(2, 3)",
        "exponentiation method": "x = (2).__p" + "ow__(3)",
        "direct true division method": "x = (3).__truediv__(2)",
        "true division helper": "x = truediv(3, 2)",
        "division module import": "from operator import truediv as divide",
        "true divide attribute": "x = obj.true_divide(3, 2)",
        "float conversion": "n = float(3)",
        "complex conversion": "n = complex(3)",
        "rounding": "n = round(3)",
        "decimal import": "from decimal import Decimal",
        "decimal constructor": "n = Decimal(3)",
        "fractions module import": "import fractions",
        "fractions other member": "from fractions import gcd",
        "fraction conversion": "x = Fraction.from_float(3)",
        "dynamic evaluation": 'eval("1")',
        "dynamic execution": 'exec("x = 1")',
        "compiled dynamic execution": 'exec(compile("x = 1", "test", "exec"))',
        "dynamic attribute lookup": 'getattr(obj, "st_mtime")',
        "dynamic attribute replacement": 'setattr(obj, "x", 1)',
        "dynamic attribute deletion": 'delattr(obj, "x")',
        "dynamic import": '__import__("operator")',
        "object globals": "x = f.__globals__",
        "global bindings": "x = globals()",
        "local bindings": "x = locals()",
        "attribute dictionary": "x = vars(obj)",
        "attribute enumeration": "x = dir(obj)",
        "interactive inspection": "breakpoint()",
        "stat access time": 'x = s.st_atime',
        "stat modification time": 'x = s.st_mtime',
        "stat change time": 'x = s.st_ctime',
        "stat birth time": 'x = s.st_birthtime',
        "path access time": 'x = path.getatime("a")',
        "path modification time": 'x = path.getmtime("a")',
        "path change time": 'x = path.getctime("a")',
        "timestamp conversion": "x = clock.timestamp()",
        "duration conversion": "x = clock.total_seconds()",
        "time-producing module": "import time",
        "optimization-sensitive check": "assert 2 == 3",
        "JSON default decoder": 'json.loads("1.5")',
        "JSON default constant": callback + 'json.loads("NaN", parse_float=reject_float)',
        "JSON default float": callback + 'json.loads("1.5", parse_constant=reject_float)',
        "JSON permissive hook": callback + good_load.replace("parse_float=reject_float", "parse_float=int"),
        "JSON callback returns": good_load + "\ndef reject_float(token):\n    return token\n",
        "JSON callback replacement": callback + good_load + "\nreject_float = int\n",
        "JSON callback shadowing": callback + good_load + "\ndef f(reject_float):\n    return 2",
        "JSON module alias": "import json as codec",
        "JSON assigned module alias": "codec = json",
        "AST literal parser": 'x = ast.literal_eval("1.5")',
        "JSON decoder alias": "decode = json.loads",
        "JSON indirect decoder": "decode = codec.loads",
        "JSON imported decoder": "from json import loads",
        "JSON alternate decoder": 'json.JSONDecoder().decode("1.5")',
        "JSON load from file": 'json.load(file)',
        "JSON module replacement": "json = obj",
        "JSON decoder replacement": "json.loads = obj",
        "JSON forwarded parameters": callback + good_load.replace(")", ", **other)"),
        "JSON alternate class": callback + good_load.replace(")", ", cls=Elsewhere)"),
        "JSON alternate integer parser": callback + good_load.replace(")", ", parse_int=other)"),
    }
    for label, code in snippets.items():
        rejected(scan_source, code, label)
    scan_source("import json\nfrom fractions import Fraction\n" + callback + good_load +
                "\nvalue = Fraction(1 << 3, 2)", "exact positive source")
    numeric = (b'{"n":1.25}', b'{"n":1e0}', b'{"n":NaN}',
               b'{"n":Infinity}', b'{"n":-Infinity}')
    for syntax in numeric:
        rejected(parse_document, syntax)
    require(parse_document(b'{"n":16}') == {"n": 16}, "integer decoder control")
    rejects = (("/" + "home/" + "example").encode(), b"text\x00", b"text\r\n",
               b"\xef\xbb\xbftext", b"bad\xff")
    for sample in rejects:
        rejected(hygiene, sample)
    return {"ast_rejections": sorted(snippets), "json_numeric_rejections": len(numeric),
            "hygiene_rejections": len(rejects)}


def digest(contents):
    return hashlib.sha256(contents).hexdigest()


def manifest_entries(files):
    return {name: digest(body) for name, body in files.items() if name != MANIFEST}


def verify_manifest(raw, entries):
    require(raw.endswith(b"\n") and b"\r" not in raw, "manifest must use binary LF")
    seen = {}
    ordering = []
    for line in raw[:-1].split(b"\n"):
        columns = line.split(b"  ")
        require(len(columns) == 2, "malformed manifest line")
        hex_bytes, name_bytes = columns
        require(len(hex_bytes) == 64 and all(byte in b"0123456789abcdef" for byte in hex_bytes),
                "malformed manifest digest")
        name = read_text(name_bytes)
        require(name in entries and name not in seen, "unexpected or duplicate manifest path")
        seen[name] = hex_bytes.decode("ascii")
        ordering.append(name)
    require(ordering == sorted(entries), "manifest inventory or order differs")
    require(seen == entries, "manifest digest mismatch")


def manifest_controls(raw, entries):
    controls = {
        "binary_crlf": raw.replace(b"\n", b"\r\n"),
        "digest_mismatch": (b"0" if raw.startswith(b"1") else b"1") + raw[1:],
        "malformed_line": raw.replace(b"  ", b" ", 1),
        "duplicate_line": raw + raw.split(b"\n", 1)[0] + b"\n",
        "missing_terminator": raw[:-1],
    }
    for sample in controls.values():
        rejected(verify_manifest, sample, entries)
    return sorted(controls)


def current_flags():
    return ("-I", *(("-O",) if sys.flags.optimize else ()), "-B",
            *(("-W", "error") if sys.warnoptions else ()))


def launch(script, root, flags, *options, timeout=60, environment=None):
    try:
        return subprocess.run([sys.executable, *flags, str(script), "--root", str(root), *options],
                              capture_output=True, timeout=timeout, env=environment, check=False)
    except subprocess.TimeoutExpired as issue:
        # The runner kills and reaps its child before it raises.
        raise ChildReject(13, b"TIMEOUT child process exceeded its limit\n") from issue


def no_temporary_writes(root):
    """Watch write attempts, including any file that might be removed before a snapshot."""
    active = False
    writes = []
    write_flags = os.O_APPEND | os.O_CREAT | os.O_RDWR | os.O_TRUNC | os.O_WRONLY

    def watch(event, args):
        if not active:
            return
        if event == "open" and args[2] & write_flags:
            paths = args[:1]
        elif event == "os.mkdir":
            paths = args[:1]
        elif event in ("os.rename", "os.link", "os.symlink"):
            paths = args[1:2]
        else:
            return
        for path in paths:
            if isinstance(path, (str, bytes)):
                target = Path(os.fsdecode(path)).resolve()
                if target.is_relative_to(root):
                    writes.append(event)
                    raise GuardReject("write attempt inside guard fixture")

    sys.addaudithook(watch)
    active = True
    try:
        rejected(root.joinpath("audit-positive-control").write_bytes, b"blocked")
        require(writes == ["open"], "write observer missed its positive control")
        writes.clear()
        saved = os.environ.get("TMPDIR")
        os.environ["TMPDIR"] = str(root)
        try:
            rejected(guarded_root, root)
            require(not writes, "temporary-root guard attempted a write")
        finally:
            if saved is None:
                del os.environ["TMPDIR"]
            else:
                os.environ["TMPDIR"] = saved
    finally:
        active = False
    return len(writes)


def guard_controls(root, directory):
    clean = directory.joinpath("clean")
    clean.mkdir()
    for name in INVENTORY:
        (clean.joinpath(name)).write_bytes((root.joinpath(name)).read_bytes())
    root_link = directory.joinpath("linked")
    os.symlink(clean, root_link, target_is_directory=True)
    linked_file = directory.joinpath("file-test")
    linked_file.mkdir()
    for name in INVENTORY:
        if name == CERTIFICATE:
            os.symlink(clean.joinpath(name), linked_file.joinpath(name))
        else:
            (linked_file.joinpath(name)).write_bytes((clean.joinpath(name)).read_bytes())
    initial = {path.name: digest(path.read_bytes()) for path in clean.iterdir()}
    clean_env = {key: value for key, value in os.environ.items() if key not in ("TMPDIR", "TEMP", "TMP")}
    reports = {}
    for name in SOURCES:
        options = ("--check",) if name == HERE else ()
        cases = [("root_symlink", root_link, clean_env),
                 ("unresolved_symlink_ancestor", root_link.joinpath("..", clean.name), clean_env),
                 ("file_symlink", linked_file, clean_env)]
        for digit, key in enumerate(("TMPDIR", "TEMP", "TMP")):
            value = root_link if digit == 1 else clean
            cases.append((f"inside_{key}", clean, dict(clean_env, **{key: str(value)})))
        accepted_controls = []
        for label, target, environment in cases:
            live = launch(root.joinpath(name), target, current_flags(), *options, environment=environment)
            require(live.returncode == 12 and not live.stdout and
                    live.stderr.startswith(b"GUARD-REJECT "), f"{name} accepted {label}")
            after = {path.name: digest(path.read_bytes()) for path in clean.iterdir()
                     if path.is_file() and not path.is_symlink()}
            require(after == initial and len(list(clean.iterdir())) == len(initial),
                    "a guard control modified the root")
            accepted_controls.append(label)
        reports[name] = accepted_controls
    return {"entrypoints": reports, "write_attempts_inside_root": no_temporary_writes(clean)}


def timeout_control(root):
    try:
        launch(root.joinpath(PRIMARY), root, current_flags(), "--math-only", timeout=0)
    except ChildReject as issue:
        code, message = issue.args
        require(code == 13 and message.startswith(b"TIMEOUT "), "timeout was misclassified")
        return code
    raise GuardReject("zero-deadline subprocess unexpectedly completed")


def evidence(script, root, flags):
    live = launch(root.joinpath(script), root, flags)
    if live.returncode or live.stderr:
        raise ChildReject(live.returncode or 1, live.stderr)
    return live.stdout


def replay(root):
    jobs = [(label, script, flags) for label, flags in MODES for script in (PRIMARY, ORACLE, AUDIT)]
    with ThreadPoolExecutor(max_workers=len(jobs)) as workers:
        tasks = [workers.submit(evidence, script, root, flags) for label, script, flags in jobs]
        reports = {(label, script): task.result() for (label, script, flags), task in zip(jobs, tasks)}
    first = MODES[0][0]
    for script in (PRIMARY, ORACLE, AUDIT):
        require(all(reports[label, script] == reports[first, script] for label, _ in MODES),
                f"execution mode changed stdout for {script}")
    return tuple(parse_document(reports[first, script]) for script in (PRIMARY, ORACLE, AUDIT))


def build_receipt(root):
    files = {name: (root.joinpath(name)).read_bytes() for name in sorted(INVENTORY)}
    entries = manifest_entries(files)
    verify_manifest(files[MANIFEST], entries)
    bodies = {name: hygiene(body) for name, body in files.items()}
    for name in SOURCES:
        scan_source(bodies[name], name)
    exactness = scan_controls()
    manifest_tests = manifest_controls(files[MANIFEST], entries)
    with tempfile.TemporaryDirectory(dir=temporary_base(root), prefix="double-cover-guards-") as work:
        guards = guard_controls(root, Path(work))
    primary, oracle, audit = replay(root)
    comparison = {
        "families": [{key: value for key, value in row.items() if key != "matching_numbers"}
                     for row in oracle["families"]],
        "cases": [{key: value for key, value in row.items() if key != "matching_number"}
                  for row in oracle["cases"]],
    }
    require(primary == comparison, "verifiers disagree on shared claims")
    counts = {"normalized_matrices": sum(n for row in primary["families"] for _, n in row["ranks"]),
              "strict_matrices": sum(row["strict"] for row in primary["families"]),
              "enumerated_gauge_checks": sum(row["gauges"] for row in primary["families"]),
              "explicit_witnesses": len(primary["cases"]),
              "witness_gauge_checks": sum(row["gauges"] for row in primary["cases"]),
              "semantic_pairs": len(audit["semantic"]), "certificate_mutations": len(audit["tamper"]),
              "crash_controls": audit["score"]["crashes"], "bundle_files": len(files),
              "bytecode_entries": sum(name.endswith(".pyc") or name == "__pycache__" for name in files)}
    counts["equality_matrices"] = counts["normalized_matrices"] - counts["strict_matrices"]
    return {"status": "PASS", "counts": counts, "families": oracle["families"],
            "witnesses": oracle["cases"], "mutation_audit": audit, "exactness": exactness,
            "manifest_controls": manifest_tests, "path_controls": guards,
            "timeout_control_exit": timeout_control(root),
            "parity_modes": [label for label, flags in MODES]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path("."), type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="verify the sealed bundle and receipt")
    modes.add_argument("--measure", action="store_true", help="emit live receipt for resealing")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    try:
        walk(Path(__file__), False)
        root = guarded_root(args.root)
        if not args.worker:
            mode = "--measure" if args.measure else "--check"
            result = launch(root.joinpath(HERE), root, current_flags(), mode, "--worker", timeout=300)
            sys.stdout.buffer.write(result.stdout)
            sys.stderr.buffer.write(result.stderr)
            return result.returncode
        receipt = build_receipt(root)
        report = (json.dumps(receipt, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("utf-8")
        if not args.measure:
            require((root.joinpath(RECEIPT)).read_bytes() == report, "sealed receipt differs from live replay")
        sys.stdout.buffer.write(report)
        return 0
    except GuardReject as issue:
        print(f"GUARD-REJECT {issue}", file=sys.stderr)
        return 12
    except ChildReject as issue:
        code, message = issue.args
        sys.stderr.buffer.write(message)
        return code
    except OSError:
        print("GUARD-REJECT bundle file or temporary workspace unavailable", file=sys.stderr)
        return 12


if __name__ == "__main__":
    sys.exit(main())
