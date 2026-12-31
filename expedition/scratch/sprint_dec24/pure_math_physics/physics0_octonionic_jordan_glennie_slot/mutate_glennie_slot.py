"""Exercise both mathematical verifiers and classify live negative controls."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


ENGINES = ("verify_glennie_slot.py", "independent_oracle.py")
ENTRYPOINTS = (*ENGINES, "mutate_glennie_slot.py", "verify_bundle.py")
SEALED = tuple(sorted((*ENTRYPOINTS, "README.md", "MANUSCRIPT.md", "CERTIFICATES.json",
                       "BUNDLE_RECEIPT.json")))
MANIFEST = "SHA256SUMS.txt"
CERT = "CERTIFICATES.json"

# Each row changes the same mathematical feature through a different implementation.
PAIRS = (
    ("fano_orientation", ('"176"', '"167"'),
     ("return sign, index + half", "return -sign, index + half")),
    ("jordan_factor", ("weight=F(1, 2)", "weight=F(1, 3)"),
     ("diagonal.append(2 *", "diagonal.append(3 *")),
    ("uc_slot", ("w = U(C, ab)", "w = U(B, ab)"),
     ("w = self.twice_u(C, pq)", "w = self.twice_u(B, pq)")),
    ("quadratic_representation", ("(2, J(x, J(x, y)))", "(3, J(x, J(x, y)))"),
     ("self.scale(x, 2 * self.pairing(x, y))", "self.scale(x, 3 * self.pairing(x, y))")),
    ("operator_sign", ("R = J(C, combine((1, ba), (-1, ab_order)))", "R = J(C, combine((-1, ba), (1, ab_order)))"),
     ("difference = self.add(ba, self.scale(ab, -1))", "difference = self.add(ab, self.scale(ba, -1))")),
    ("glennie_coefficient", ("(2, triple(U(A, U(B, C)), C, ab))", "(3, triple(U(A, U(B, C)), C, ab))"),
     ("self.add(self.add(left, self.scale(right, -1)), difference)", "self.add(self.add(self.scale(left, 2), self.scale(right, -1)), difference)")),
    ("trace_projection", ("q = trace(operator)", "q = operator[(0, 0, 0)]"),
     ("q32 = sum(operator[0])", "q32 = operator[0][0]")),
    ("mixing_sign", ("(d * e + c * f) * transverse", "(d * e - c * f) * transverse"),
     ("(e*d + f*c) * inner", "(e*d - f*c) * inner")),
    ("drop_h7", ("for value in h[4:]", "for value in h[4:7]"),
     ("inner(h[4:], h[4:])\n\n\ndef entry_map", "inner(h[4:7], h[4:7])\n\n\ndef entry_map")),
    ("admit_h0", ("transverse = sum(value ** 2 for value in h[4:])",
                  "transverse = h[0]**2 + sum(value ** 2 for value in h[4:])"),
     ("(e*d + f*c) * inner(h[4:], h[4:])", "(e*d + f*c) * (inner(h[4:], h[4:]) + h[0]**2)")),
    ("bound_constant", ("BOUND = F(4, 27)", "BOUND = F(4, 26)"),
     ("LIMIT = Fraction(4, 27)", "LIMIT = Fraction(4, 26)")),
    ("sos_cubic_center", ("(v - F(1, 3)) ** 2", "(v - F(1, 4)) ** 2"),
     ("center = Fraction(1, 3)", "center = Fraction(1, 4)")),
    ("lagrange_square", ('(c * e - d * f) ** 2, "Lagrange square"',
                         '(c * e + d * f) ** 2, "Lagrange square"'),
     ("align, balance = (e*c - f*d)**2", "align, balance = (e*c + f*d)**2")),
    ("signed_saturation", ("sign * BOUND\n", "-sign * BOUND\n"),
     ("yield f\"{sign:+d}_{label}\", p, sign * LIMIT", "yield f\"{sign:+d}_{label}\", p, -sign * LIMIT")),
    ("radical_multiplication", ("(1, 2, 3, 6)[i & j]", "(1, 3, 3, 6)[i & j]"),
     ("a*w + 2*b*x + 3*c*y + 6*d*z", "a*w + 3*b*x + 3*c*y + 6*d*z")),
)

CERTIFICATE_EDITS = (
    ("schema", ("version",), 2),
    ("variable", ("variables", 13), "h6"),
    ("fano", ("fano", 1, 2), -4),
    ("polarizations", ("algebra", "jordan_polarizations"), 3653),
    ("trace_coefficient", ("polynomials", "Q", 0, 1), "3"),
    ("trace_exponent", ("polynomials", "Q", 0, 0, 8), 9),
    ("glennie_entry", ("polynomials", "G8", 0, 1, 0, 1), "0"),
    ("operator_entry", ("polynomials", "R", 0, 1, 0, 1), "7"),
    ("trace_glennie", ("polynomials", "trace_G8"), [[[], "1"]]),
    ("sos_bound", ("sos", "bound"), "4/26"),
    ("signed_value", ("witnesses", "-1_axis", "Q"), "4/27"),
    ("interior_coordinate", ("witnesses", "interior_axis", "point", 0), "4/5"),
)

CRASHES = (
    ("OSError", 'raise OSError("control")'),
    ("SyntaxError", 'import ast\n    ast.parse("(")'),
    ("NameError", "unknown_control_name"),
    ("TypeError", "len(0)"),
    ("ZeroDivisionError", "1 // 0"),
    ("ImportError", "from fractions import no_such_fraction"),
)
ENTRY_ANCHORS = (
    ("def mathematics():\n", "def compare_certificate(root, computed):\n"),
    ("def computations():\n", "def validate_certificate(root, results):\n"),
)

AST_CASES = (
    ("literal", ENGINES[0], "result = 0.25"),
    ("eval", ENGINES[1], 'result = eval("1")'),
    ("aliased_math", ENTRYPOINTS[2], "import math as m\nresult = m.sqrt(2)"),
    ("math_escape", ENTRYPOINTS[3], "import math as m\nother = m"),
    ("math_from", ENGINES[0], "from math import sqrt as square_root"),
    ("imaginary_literal", ENGINES[1], "result = 1j"),
    ("builtins_dispatch", ENTRYPOINTS[2], "import builtins as b"),
    ("builtin_alias", ENTRYPOINTS[3], "f = getattr"),
    ("true_division", ENGINES[0], "result = 1 / 2"),
    ("module_registry", ENGINES[1], 'from sys import modules as registry\nresult = registry["math"].sqrt(2)'),
)


class SuiteFailure(Exception):
    pass


def insist(condition, detail):
    if not condition:
        raise SuiteFailure(detail)


def guarded_root(argument, unsealed):
    raw = os.path.join(os.getcwd(), os.fspath(argument))
    current = os.sep
    for part in raw.split(os.sep):
        if part:
            current = os.path.join(current, part)
        insist(stat.S_ISDIR(os.lstat(current).st_mode), "root contains a symlink or non-directory")
    checker = Path(raw).joinpath("verify_bundle.py")
    insist(stat.S_ISREG(os.lstat(checker).st_mode), "guard must be a regular file")
    outcome = invoke(checker, raw, "--guard-only", *(["--unsealed"] if unsealed else []))
    insist(outcome.returncode == 0 and not outcome.stderr,
           outcome.stderr.decode("utf-8", errors="replace").strip())
    return Path(raw).resolve(strict=True)


def invoke(script, root, *flags, env=None):
    python_flags = ["-I", "-B", "-W", "error", *(["-O"] * sys.flags.optimize)]
    return subprocess.run([sys.executable, *python_flags, str(script), "--root", str(root), *flags],
                          capture_output=True, check=False, env=env, timeout=45)


def classify(result):
    if result.returncode == 0 and not result.stderr:
        return "survivor"
    if result.stdout:
        return "unexpected"
    if result.returncode == 2 and result.stderr.startswith(b"MATH REJECT "):
        return "kill"
    if result.returncode == 3 and result.stderr.startswith(b"CERTIFICATE REJECT "):
        return "certificate"
    if result.returncode == 5 and result.stderr.startswith(b"CRASH "):
        return "crash"
    if result.returncode == 4 and result.stderr.startswith(b"GUARD REJECT "):
        return "guard"
    return "unexpected"


def replace_once(path, old, new):
    source = path.read_text(encoding="utf-8")
    insist(source.count(old) == 1, f"mutation anchor count in {path.name}: {old}")
    path.write_text(source.replace(old, new, 1), encoding="utf-8")


def clone(payloads, place):
    place.mkdir()
    for name, data in payloads.items():
        (place.joinpath(name)).write_bytes(data)
    return place


def snapshot(root):
    # The guard already checked every source. A temporary seal supports a first write.
    files = {name: (root.joinpath(name)).read_bytes() for name in SEALED if name != "BUNDLE_RECEIPT.json"}
    files["BUNDLE_RECEIPT.json"] = b"{}\n"
    files[MANIFEST] = b"".join(f"{sha256(files[name]).hexdigest()}  {name}\n".encode("ascii")
                               for name in SEALED)
    return files


def expectation(result, kind, label):
    actual = classify(result)
    insist(actual == kind, f"{label} expected {kind}, got {actual}: "
           f"{result.stderr.decode('utf-8', errors='replace').strip()}")


def math_trials(payloads, directory):
    tasks = []

    def semantic(engine, pair, edit):
        case = clone(payloads, directory.joinpath(f"math-{pair}-{engine}"))
        replace_once(case.joinpath(engine), *edit)
        result = invoke(case.joinpath(engine), case, "--pure-math")
        expectation(result, "kill", f"{pair} / {engine}")
        return result

    def certificate(label, path, bad):
        case = clone(payloads, directory.joinpath(f"certificate-{label}"))
        data = json.loads(payloads[CERT])
        node = data
        for key in path[:-1]:
            node = node[key]
        insist(node[path[-1]] != bad, f"certificate edit changes no value: {label}")
        node[path[-1]] = bad
        (case.joinpath(CERT)).write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n",
                                 encoding="ascii")
        for engine in ENGINES:
            expectation(invoke(case.joinpath(engine), case, "--unsealed"), "certificate", f"{label} / {engine}")

    def crash(engine, phase, error, statement, anchor):
        case = clone(payloads, directory.joinpath(f"crash-{phase}-{error}-{engine}"))
        replace_once(case.joinpath(engine), anchor, anchor + "    " + statement + "\n")
        flags = ("--pure-math",) if phase == "math" else ("--unsealed",)
        result = invoke(case.joinpath(engine), case, *flags)
        expectation(result, "crash", f"{phase} {error} / {engine}")
        insist(result.stderr == f"CRASH {phase} {error}\n".encode("ascii"), "incorrect crash stage or type")
        return phase, result

    with ThreadPoolExecutor(max_workers=4) as workers:
        for label, primary, oracle in PAIRS:
            for engine, edit in zip(ENGINES, (primary, oracle)):
                tasks.append(workers.submit(semantic, engine, label, edit))
        certificate_tasks = [workers.submit(certificate, *edit) for edit in CERTIFICATE_EDITS]
        crash_tasks = []
        for engine, (math_anchor, cert_anchor) in zip(ENGINES, ENTRY_ANCHORS):
            for error, statement in CRASHES:
                crash_tasks.append(workers.submit(crash, engine, "math", error, statement, math_anchor))
            crash_tasks.append(workers.submit(crash, engine, "certificate", *CRASHES[0], cert_anchor))
        semantic_results = [task.result() for task in tasks]
        for task in certificate_tasks:
            task.result()
        crashes = [task.result() for task in crash_tasks]

    return {
        "semantic_pairs": len(PAIRS), "semantic_mutants": len(semantic_results),
        "semantic_kills": sum(classify(result) == "kill" for result in semantic_results),
        "survivors": sum(classify(result) == "survivor" for result in semantic_results),
        "semantic_features": [name for name, *_ in PAIRS],
        "certificate_cases": len(CERTIFICATE_EDITS), "certificate_rejections": 2 * len(certificate_tasks),
        "certificate_edits": [name for name, *_ in CERTIFICATE_EDITS],
        "crash_controls": len(crashes), "crash_as_kill": sum(classify(result) == "kill" for _, result in crashes),
        "certificate_stage_crashes": sum(phase == "certificate" for phase, _ in crashes),
        "crash_types": [name for name, _ in CRASHES],
    }


def guard_trials(payloads, directory):
    reference = clone(payloads, directory.joinpath("reference"))
    controls = []

    def record(label, scripts, root, message, env=None, bypass_hashes=False):
        controls.append((label, scripts, root, message, env, bypass_hashes))

    root_link = directory.joinpath("linked-root")
    root_link.symlink_to(reference, target_is_directory=True)
    record("symlinked_root", reference, root_link, "symlink or non-directory")

    parent = directory.joinpath("real-parent")
    parent.mkdir()
    nested = clone(payloads, parent.joinpath("nested"))
    parent_link = directory.joinpath("linked-parent")
    parent_link.symlink_to(parent, target_is_directory=True)
    record("symlinked_parent", reference, parent_link.joinpath(nested.name), "symlink or non-directory")
    record("symlinked_parent_before_dotdot", reference, root_link.joinpath("..", reference.name),
           "symlink or non-directory")

    file_link = clone(payloads, directory.joinpath("linked-file"))
    (file_link.joinpath(CERT)).unlink()
    (file_link.joinpath(CERT)).symlink_to(reference.joinpath(CERT))
    record("symlinked_file", reference, file_link, f"bundle file is not regular: {CERT}")

    record("tmpdir_inside", reference, reference, "TMPDIR is inside the root",
           {**os.environ, "TMPDIR": str(reference)})
    record("tmpdir_resolves_inside", reference, reference, "TMPDIR is inside the root",
           {**os.environ, "TMPDIR": str(root_link)})

    for label, data, message in (
        ("manifest_crlf", payloads[MANIFEST].replace(b"\n", b"\r\n"), "manifest format"),
        ("manifest_garbage", payloads[MANIFEST] + b"extra", "manifest format"),
        ("manifest_missing_entry", payloads[MANIFEST].split(b"\n", 1)[1], "manifest format"),
        ("manifest_duplicate", b"\n".join([payloads[MANIFEST].split(b"\n", 1)[0],
                                         *payloads[MANIFEST].split(b"\n")[0:-2]]) + b"\n",
         "manifest filenames"),
    ):
        case = clone(payloads, directory.joinpath(label))
        (case.joinpath(MANIFEST)).write_bytes(data)
        record(label, reference, case, message)
    for label, name in (("extra_file", "extra.txt"), ("missing_file", CERT)):
        case = clone(payloads, directory.joinpath(label))
        if label == "extra_file":
            (case.joinpath(name)).touch()
        else:
            (case.joinpath(name)).unlink()
        record(label, reference, case, "bundle file inventory")
    changed = clone(payloads, directory.joinpath("hash"))
    (changed.joinpath("README.md")).write_bytes(payloads["README.md"] + b"\n")
    record("manifest_digest", reference, changed, "manifest digest mismatch")

    for label, script, snippet in AST_CASES:
        case = clone(payloads, directory.joinpath(f"ast-{label}"))
        with (case.joinpath(script)).open("ab") as stream:
            stream.write(("\n" + snippet + "\n").encode("ascii"))
        record(f"ast_{label}", reference, case, "AST ", bypass_hashes=True)

    def demand(control, engine):
        label, scripts, root, message, env, unsealed = control
        if engine == ENTRYPOINTS[3]:
            flags = ("--guard-only", "--unsealed") if unsealed else ("--check",)
        else:
            flags = ("--unsealed",) if unsealed else ()
        result = invoke(scripts.joinpath(engine), root, *flags, env=env)
        expectation(result, "guard", f"{label} / {engine}")
        insist(message.encode("ascii") in result.stderr, f"{label} rejected by wrong guard / {engine}")

    with ThreadPoolExecutor(max_workers=4) as workers:
        tasks = [workers.submit(demand, control, engine) for control in controls for engine in ENTRYPOINTS]
        for task in tasks:
            task.result()
    return {"guard_cases": len(controls), "guard_rejections": len(tasks),
            "guards": [label for label, *_ in controls]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--unsealed", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    try:
        root = guarded_root(args.root, args.unsealed)
    except (OSError, RuntimeError, SuiteFailure, subprocess.TimeoutExpired) as error:
        print(f"GUARD REJECT {error}", file=sys.stderr)
        return 4
    try:
        payloads = snapshot(root)
        with tempfile.TemporaryDirectory(prefix="glennie-mutations-") as directory:
            workspace = Path(directory)
            trials = math_trials(payloads, workspace)
            trials.update(guard_trials(payloads, workspace))
    except (OSError, RuntimeError, SuiteFailure, subprocess.TimeoutExpired) as error:
        print(f"SUITE REJECT {error}", file=sys.stderr)
        return 1
    print(json.dumps(trials, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
