"""Inject paired mathematical faults, corrupt certificates, and audit crashes."""
import argparse
import ast
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


ENGINES = ("verify_ore_double_covers.py", "independent_oracle.py")
INVENTORY = set(ENGINES) | {
    "README.md", "MANUSCRIPT.md", "mutate_ore_double_covers.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
}
CLASSES = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError",
           "RuntimeError", "SyntaxError")

# Each pair changes the same mathematical operation. Edits are scoped to functions.
PAIRS = (
    ("omit common corner of anchor",
     ("anchor", " ^ signs[0][0]", ""),
     ("normalize", "entry ^ table[0][0]", "entry")),
    ("omit first-column row correction",
     ("anchor", " ^ row[0]", ""),
     ("normalize", "entry ^ row[0]", "entry")),
    ("omit first-row column correction",
     ("anchor", " ^ signs[0][j]", ""),
     ("normalize", "entry ^ table[0][0] for entry in table[0]",
      "table[0][0] for entry in table[0]")),
    ("omit left vertex switches",
     ("switch", " ^ (mask >> i & 1)", ""),
     ("relabel", " + left[i]", "")),
    ("omit right vertex switches",
     ("switch", " ^ (mask >> (p + j) & 1)", ""),
     ("relabel", " + right[j]", "")),
    ("omit the last column in rank",
     ("binary_rank", "enumerate(row)", "enumerate(row[:-1])"),
     ("nullity_rank", "enumerate(row)", "enumerate(row[:-1])")),
    ("count every nonzero row as independent",
     ("binary_rank", "return len(pivots)", "return sum(any(row) for row in matrix)"),
     ("nullity_rank", "return width - (kernel_size.bit_length() - 1)",
      "return sum(any(row) for row in table)")),
    ("exclude rank one from equality",
     ("equality_rank", "rank <= 1", "rank == 0"),
     ("extremal", "rank < 2", "rank == 0")),
    ("include rank two in equality",
     ("equality_rank", "rank <= 1", "rank <= 2"),
     ("extremal", "rank < 2", "rank <= 2")),
    ("omit lifts starting on sheet one",
     ("edges", "for x in range(2)", "for x in (0,)"),
     ("cover_graph", "if (x + y) % 2 == table[i][j]:",
      "if x == 0 and (x + y) % 2 == table[i][j]:")),
    ("ignore shared endpoints in conflicts",
     ("conflict", "return shared or cross", "return cross"),
     ("cover_graph", "closed = (neighbours | second) - {k}", "closed = second - {k}")),
    ("ignore joining edges in conflicts",
     ("conflict", "return shared or cross", "return shared"),
     ("cover_graph", "closed = (neighbours | second) - {k}", "closed = neighbours")),
    ("assign distinct colours to the two lifts of each base edge",
     ("lift_pairs", "i * q + j for", "2 * (i * q + j) + x for"),
     ("base_pair_table", "edge // 2 for", "edge for")),
    ("repeat the first lift class as its own sheet mate",
     ("triple_classes", "x ^ sheet", "x"),
     ("paired_triple", "i ^ 1 for", "i for")),
    ("allow reuse of base edges between triples",
     ("disjoint_triples", "return len({cell for triple in triples for cell in triple}) == 3 * len(triples)",
      "return all(len(set(triple)) == 3 for triple in triples)"),
     ("packing_is_disjoint", " or taken.intersection(group)", "")),
    ("charge two saved colours per triple",
     ("saving_bound", "p * q - count", "p * q - 2 * count"),
     ("palette_size", "p * q - len(packing)", "p * q - 2 * len(packing)")),
    ("reuse the first two colours for every witnessed triple",
     ("packed_colours", "colours[edge] = 2 * number + side", "colours[edge] = side"),
     ("replace_palette", "for pair in packing:\n        for group",
      "for pair in packing:\n        colour = 0\n        for group")),
    ("truncate the matching search before testing triples",
     ("no_induced_triple", "return all(not (compatible[a] & compatible[b])\n"
      "               for a, options in enumerate(compatible) for b in options)", "return True"),
     ("maximum_independent", "nonlocal best\n        while",
      "nonlocal best\n        if len(chosen) == 2:\n            best = chosen\n            return\n        while")),
)


class AuditFailure(Exception):
    pass


class GuardReject(Exception):
    pass


class Timeout(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise AuditFailure(reason)


def checked_path(raw, directory):
    path = Path.cwd().joinpath(raw)
    current = Path(path.anchor)
    for index, component in enumerate(path.parts[1:], 2):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        is_kind = stat.S_ISDIR if directory or index < len(path.parts) else stat.S_ISREG
        if stat.S_ISLNK(mode) or not is_kind(mode):
            raise GuardReject("invalid path component")
    return path


def guard(root):
    try:
        root = checked_path(root, True)
        canonical = root.resolve(strict=True)
        for var in ("TMPDIR", "TEMP", "TMP"):
            value = os.environ.get(var)
            if value and Path(value).resolve().is_relative_to(canonical):
                raise GuardReject("temporary directory points inside bundle")
        temporary_base(canonical)
        for name in sorted(INVENTORY):
            checked_path(root.joinpath(name), False)
        if {x.name for x in root.iterdir()} != INVENTORY:
            raise GuardReject("bundle inventory differs")
        return root
    except (OSError, RuntimeError) as error:
        raise GuardReject("bundle path is inaccessible") from error


def temporary_base(root):
    chosen = next((os.environ[var] for var in ("TMPDIR", "TEMP", "TMP") if os.environ.get(var)),
                  "/tmp")
    base = Path(chosen).resolve()
    if base.is_relative_to(root):
        raise GuardReject("temporary workspace points inside bundle")
    return base


def child(script, root, mode, certificate=None):
    optimize = ("-O",) if sys.flags.optimize else ()
    warnings = ("-W", "error") if sys.warnoptions else ()
    command = [sys.executable, "-I", *optimize, "-B", *warnings, str(script), "--root",
               str(root), mode]
    if certificate is not None:
        command.extend(("--certificate", str(certificate)))
    try:
        return subprocess.run(command, capture_output=True, timeout=60, check=False)
    except subprocess.TimeoutExpired as issue:
        # The runner kills and reaps the timed-out child before raising.
        raise Timeout("engine exceeded 60 seconds") from issue


def rewrite(source, edit):
    function, old, new = edit
    matches = [item for item in ast.parse(source).body if isinstance(item, ast.FunctionDef)
               and item.name == function]
    check(len(matches) == 1, f"ambiguous source function in mutation {function}")
    block = matches[0]
    lines = source.splitlines(keepends=True)
    start, stop = block.lineno - 1, block.end_lineno
    body = "".join(lines[start:stop])
    check(body.count(old) == 1 and old != new, f"stale mutation anchor in {function}")
    return "".join(lines[:start]) + body.replace(old, new, 1) + "".join(lines[stop:])


def classify(result):
    if result.returncode == 0 and not result.stderr:
        return "accepted"
    if not result.stdout:
        for code, stage in ((10, b"MATH-REJECT "), (11, b"CERT-REJECT "),
                            (12, b"GUARD-REJECT "), (13, b"TIMEOUT ")):
            if result.returncode == code and result.stderr.startswith(stage):
                return stage.decode("ascii").strip()
    return "crash"


def scoring(observations):
    out = {"kills": 0, "crashes": 0, "crash_as_kill": 0, "wrong_outcome": 0}
    for actual, expected, counted_as_kill in observations:
        out["kills"] += counted_as_kill
        out["crashes"] += actual == "crash"
        out["crash_as_kill"] += actual == "crash" and counted_as_kill
        out["wrong_outcome"] += actual != expected
    return out


def require_clean_score(report):
    check(report["crash_as_kill"] == 0, "crash credited as a kill")
    check(report["wrong_outcome"] == 0, "unexpected engine outcome")


def reject_float(token):
    raise AuditFailure("noninteger number in source certificate")


def replace_item(container, index, value):
    container[index] = value


def certificate_variants(raw):
    original = json.loads(raw.decode("utf-8", "strict"), parse_float=reject_float,
                          parse_constant=reject_float)
    mutations = (
        ("unknown version", lambda d: d.update(format=2)),
        ("missing format", lambda d: d.pop("format")),
        ("extra top-level member", lambda d: d.update(extra=0)),
        ("omit required example", lambda d: d["cases"].pop()),
        ("repeat example", lambda d: d["cases"].append(d["cases"][0])),
        ("wrong rank", lambda d: d["cases"][0].update(rank=1)),
        ("Boolean rank", lambda d: d["cases"][0].update(rank=False)),
        ("non-bit sign", lambda d: replace_item(d["cases"][0]["signs"][0], 0, 2)),
        ("Boolean sign", lambda d: replace_item(d["cases"][0]["signs"][0], 0, True)),
        ("short sign row", lambda d: d["cases"][0]["signs"][0].pop()),
        ("wrong dimensions", lambda d: d["cases"][0].update(shape=[3, 2])),
        ("false colour bound", lambda d: d["cases"][-1].update(bound=59)),
        ("monochromatic conflict", lambda d: replace_item(d["cases"][0]["colours"], 0, 1)),
        ("omit last colour", lambda d: d["cases"][-1]["colours"].pop()),
        ("negative colour", lambda d: replace_item(d["cases"][0]["colours"], 0, -1)),
        ("Boolean colour", lambda d: replace_item(d["cases"][0]["colours"], 0, False)),
        ("overlapping witnessed triples", lambda d: replace_item(d["cases"][-1]["triples"],
            1, d["cases"][-1]["triples"][0])),
        ("out-of-range base edge", lambda d: replace_item(d["cases"][-1]["triples"][0], 0, [8, 0])),
        ("repeated row in triple", lambda d: replace_item(d["cases"][-1]["triples"][0], 1, [0, 1])),
    )
    yield "invalid UTF-8", b"\xff" + raw
    yield "UTF-8 byte order mark", b"\xef\xbb\xbf" + raw
    yield "duplicate JSON key", b'{"format": 1, ' + raw[1:]
    yield "floating-point token", raw.replace(b'"format": 1', b'"format": 1.0', 1)
    yield "nonfinite token", raw.replace(b'"format": 1', b'"format": NaN', 1)
    for label, edit in mutations:
        fresh = json.loads(json.dumps(original), parse_float=reject_float, parse_constant=reject_float)
        edit(fresh)
        yield label, (json.dumps(fresh, sort_keys=True) + "\n").encode("utf-8")


def verify_mutations(root, workspace):
    programs = [(root.joinpath(name)).read_text(encoding="utf-8") for name in ENGINES]
    mutant = workspace.joinpath("mutant.py")
    candidate = workspace.joinpath("certificate.json")
    original = (root.joinpath("CERTIFICATES.json")).read_bytes()
    candidate.write_bytes(b"invalid certificate for the pure-math run")
    for name in ENGINES:
        check(classify(child(root.joinpath(name), root, "--math-only", candidate)) == "accepted",
              "math-only baseline depended on certificate contents")
        check(classify(child(root.joinpath(name), root, "--certificate-only")) == "accepted",
              "certificate baseline failed")
    observations = []
    semantic = {}
    for label, *edits in PAIRS:
        outcomes = []
        for source, edit in zip(programs, edits):
            mutant.write_text(rewrite(source, edit), encoding="utf-8")
            live = child(mutant, root, "--math-only", candidate)
            status = classify(live)
            check(status == "MATH-REJECT", f"semantic mutation {label}: {status}")
            observations.append((status, "MATH-REJECT", True))
            outcomes.append(live.stderr.decode("utf-8", "strict").strip())
        semantic[label] = outcomes

    tamper = {}
    for label, payload in certificate_variants(original):
        check(payload != original, f"unchanged certificate mutation {label}")
        candidate.write_bytes(payload)
        outcomes = []
        for name in ENGINES:
            live = child(root.joinpath(name), root, "--certificate-only", candidate)
            status = classify(live)
            check(status == "CERT-REJECT", f"certificate mutation {label}: {status}")
            observations.append((status, "CERT-REJECT", True))
            outcomes.append(live.stderr.decode("utf-8", "strict").strip())
        tamper[label] = outcomes

    crashes = {}
    fault = '("control")'
    for exception in CLASSES:
        stages = {}
        message = "'control'" if exception == "KeyError" else "control"
        for stage, function, signature in (
            ("math", "run_math", "def run_math():"),
            ("certificate", "read_certificate", "def read_certificate(path):"),
        ):
            mode = "--math-only" if stage == "math" else "--certificate-only"
            results = []
            for source in programs:
                edited = rewrite(source, (function, signature,
                                          f"{signature}\n    raise {exception}{fault}"))
                mutant.write_text(edited, encoding="utf-8")
                live = child(mutant, root, mode)
                status = classify(live)
                trace = live.stderr.decode("utf-8", "strict").splitlines()
                check(status == "crash" and live.returncode == 1 and not live.stdout and
                      bool(trace) and trace[-1] == f"{exception}: {message}",
                      f"crash control failed for {exception} in {stage}")
                observations.append((status, "crash", False))
                results.append(trace[-1])
            stages[stage] = results
        crashes[exception] = stages

    report = scoring(observations)
    require_clean_score(report)
    check(bool(observations) and observations[-1][0] == "crash", "missing live crash")
    actual, expected, _ = observations[-1]
    bad_score = scoring([*observations[:-1], (actual, expected, True)])
    check(bad_score["crash_as_kill"] > 0, "self-check failed to detect a crash kill")
    try:
        require_clean_score(bad_score)
    except AuditFailure:
        self_check = bad_score["crash_as_kill"]
    else:
        raise AuditFailure("self-check accepted a crash credited as a kill")
    return {"semantic": semantic, "tamper": tamper, "crash_controls": crashes,
            "score": report, "injected_crash_as_kill": self_check}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("."))
    args = parser.parse_args()
    try:
        checked_path(Path(__file__), False)
        root = guard(args.root)
        base = temporary_base(root.resolve())
        with tempfile.TemporaryDirectory(dir=base, prefix="double-cover-audit-") as directory:
            result = verify_mutations(root, Path(directory))
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
        return 0
    except AuditFailure as issue:
        print("MATH-REJECT", issue, file=sys.stderr)
        return 10
    except GuardReject as issue:
        print("GUARD-REJECT", issue, file=sys.stderr)
        return 12
    except Timeout as issue:
        print("TIMEOUT", issue, file=sys.stderr)
        return 13
    except OSError:
        print("GUARD-REJECT audit source or temporary workspace unavailable", file=sys.stderr)
        return 12


if __name__ == "__main__":
    sys.exit(main())
