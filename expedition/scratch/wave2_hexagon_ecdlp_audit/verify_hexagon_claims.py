#!/usr/bin/env python3
"""Offline release checks and fixed Gaussian examples. No proof or solver is run."""
import ast
import hashlib
import json
import re
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PRIOR = ROOT.parent / "portal_hexagon_2612_02490"
EVIDENCE = ROOT / "evidence"
RELEASE = ROOT / "ec_dlog_lean"
TAG = "ec-dlog-lean-v1"
COMMIT = "da1a0f64cfafdffb6dc58934c458d2684a0ea0b2"
MATHLIB = "5450b53e5ddc75d46418fabb605edbf36bd0beb6"
PREFIX = "lean/ec-dlog-lean/"
PROJECT = RELEASE / TAG / PREFIX


def require(test, reason):
    if not test:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    prefix = b"blob %d\0" % len(data)
    return hashlib.sha1(prefix + data, usedforsecurity=False).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def asset(doc, name, path, pin):
    matches = [a for a in doc["assets"] if a["name"] == name]
    require(len(matches) == 1, name)
    record = matches[0]
    data = path.read_bytes()
    require(len(data) == record["size"] and sha(data) == pin, name + " size or hash")
    require(record["digest"] == "sha256:" + pin, name + " release digest")


def manifest_lines(path):
    entries = {}
    for line in path.read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in entries and re.fullmatch("[0-9a-f]{64}", digest), name)
        entries[name] = digest
    return entries


def release_files():
    meta = read_json(RELEASE / "release.json")
    ref = read_json(RELEASE / "ref.json")
    tree = read_json(RELEASE / "tree.json")
    require(meta["tag_name"] == TAG and ref["ref"] == "refs/tags/" + TAG, "release tag")
    require(ref["object"]["type"] == "commit" and not tree["truncated"], "Git metadata")
    require(COMMIT == ref["object"]["sha"] == tree["sha"] == meta["target_commitish"], "commit")
    name = "ec-dlog-lean-source.zip"
    pin = "23522847bda07875b515a12bc805318237f2c69de14a7ccbe6972577c9f12471"
    asset(meta, name, RELEASE / name, pin)
    sums = RELEASE / "SHA256SUMS.txt"
    asset(meta, sums.name, sums, "ccf992826204974c42c1c0683a09aa4bf501dd72c5ef0370032594411e677d79")
    require(manifest_lines(sums)[name] == pin, "release checksum list")
    blobs = {e["path"]: e["sha"] for e in tree["tree"]
             if e["type"] == "blob" and e["path"].startswith(PREFIX)}
    with ZipFile(RELEASE / name) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) == 600, "source archive member set")
        files = {n.removeprefix(TAG + "/" + PREFIX): z.read(n) for n in names
                 if n.startswith(TAG + "/" + PREFIX)}
    require(len(files) == 566 and blobs == {PREFIX + n: git_blob(b) for n, b in files.items()},
            "source archive differs from tagged Git subtree")
    local = {p.relative_to(PROJECT).as_posix(): p.read_bytes()
             for p in PROJECT.rglob("*") if p.is_file()}
    require(local == files, "working copy differs from source zip")
    sources = manifest_lines(PROJECT / "verification/sources.sha256")
    require(len(sources) == 528 and all(sha(files[n]) == h for n, h in sources.items()),
            "source manifest")
    for name, oid in (("PostTuringMachine", "7654227c40a73caeba2224f30330ba66e24387f8"),
                      ("Tape", "22ad98a2f1fb5138bd715447afb3eccbc7ce7042")):
        require(git_blob((EVIDENCE / (name + ".lean")).read_bytes()) == oid, name)
    require(MATHLIB in files["certified/lakefile.toml"].decode(), "mathlib revision")
    pin = files["certified/lean-toolchain"].decode().strip()
    require(pin == "leanprover/lean4:v4.30.0-rc2", "Lean revision")
    snapshot = (RELEASE / "installed.txt").read_text(encoding="utf8").splitlines()
    print("Release matches", COMMIT, "for 566 project files and 528 manifest hashes")
    print("Required toolchain", pin, "in recorded elan list:", pin in snapshot)
    return files


def manuscript():
    meta = read_json(EVIDENCE / "manuscript-release.json")
    require(meta["tag_name"] == "ec-dlog-sqrt12-v1", "manuscript release")
    archive = EVIDENCE / "github-v1.zip"
    asset(meta, "hexagon-source.zip", archive,
          "b9769c5d6dc6e097dda6e47d97e60aa7d3fdab075c5247f6ae8d2e86ea802f3b")
    hx = EVIDENCE / "hexagon-v1.zip"
    require(sha(hx.read_bytes()) == "266e214fb4e560bc30d895ac9547cc8f6e7a0b048ae623df3c9f458898c9b8d9",
            "Hexagon zip")
    with ZipFile(hx) as a, ZipFile(archive) as b:
        tex = {n: a.read(n) for n in a.namelist()}
        require(len(a.namelist()) == len(tex) == len(b.namelist()) == 14, "TeX member count")
        require(tex == {n: b.read(n) for n in b.namelist()}, "TeX releases differ")
    require(tex == {p.name: p.read_bytes() for p in (EVIDENCE / "tex").glob("*.tex")}, "TeX files")
    old = {p.name: p.read_bytes() for p in (PRIOR / "src").glob("*.tex")}
    require(old.items() <= tex.items(), "mismatched prior TeX")
    info = read_json(PRIOR / "raw_paper_meta.json")
    for key, name in (("pdf", "paper.pdf"), ("page", "page.html")):
        require(sha((PRIOR / name).read_bytes()) == info[key + "_sha256"], name)
    raw = (PRIOR / "raw_paper.txt").read_bytes()
    require(sha(raw) == "636db5c56d04c5b2cb70ec37227d81547a2d7a79e7bdfd11ea7111b4053ecdda",
            "PDF text changed")
    require(len(raw.decode().splitlines()) == info["raw_text_lines"], "line convention")
    for name, line, token in (
        ("main", 79, r"\sqrt{\ln q\,\ln\ln q}"),
        ("introduction", 11, r"(c+o(1))\scale"),
        ("nets", 115, r"\label{proposition:gate}"),
        ("search", 49, "[Isolation]"),
        ("shells", 13, "[Common weights]"),
        ("cost", 151, r"T\le\SM\big(Y^{10}+Y^6 n^{d/2}\big)"),
        ("gaussian", 9, r"2^{O(s)}(N+P)^{O(1)}"),
        ("gaussian", 12, r"2^{O(s\log^2 s)}"),
    ):
        require(token in tex[name + ".tex"].decode().splitlines()[line - 1], name)
    print("Manuscript: 14 matching TeX files. Absent from prior src:", sorted(tex.keys() - old.keys()))
    print("PDF text records by LF / splitlines:", len(raw.split(b"\n")), len(raw.decode().splitlines()))


# Text lint only. Lean also has syntax extensions and generated declarations.
MARKERS = re.compile(r"\b(?:axiom|sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|"
                     r"unsafe|implemented_by|extern|opaque)\b")
CONTROL = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')


def without_comments_and_strings(text):
    """Handle nested block comments. Inside them only /- and -/ affect depth."""
    out = []
    pos = depth = 0
    while True:
        if depth:
            match = re.compile(r"/-|-/").search(text, pos)
        else:
            match = CONTROL.search(text, pos)
        if match is None:
            require(depth == 0, "unterminated comment")
            out.append(text[pos:])
            return "".join(out)
        between = text[pos:match.start()]
        out.append("\n" * between.count("\n") if depth else between)
        token = match.group()
        if token == "/-":
            depth += 1
        elif token == "-/":
            require(depth > 0, "unexpected block end")
            depth -= 1
        out.append(" " + "\n" * token.count("\n"))
        pos = match.end()


def module(path):
    for prefix in ("certified/auxiliary/", "certified/", "formal/", "checks/"):
        if path.startswith(prefix):
            return path[len(prefix):-5].replace("/", ".")
    raise ValueError(path)


def source_scan(files):
    fixture = '/- /- axiom -/ sorry -/ "admit" -- native_decide\naxiom bad : False\n'
    require(MARKERS.findall(without_comments_and_strings(fixture)) == ["axiom"], "lint fixture")
    for token in ("sorry", "admit", "native_decide", "sorryAx", "Lean.ofReduceBool"):
        require(MARKERS.search("by " + token), "missed " + token)
    paths = {module(n): n for n in files if n.endswith(".lean")}
    require(len(paths) == sum(n.endswith(".lean") for n in files) == 527, "Lean paths")
    edges, code, external = {}, {}, set()
    for m, path in paths.items():
        text = files[path].decode()
        code[m] = clean = without_comments_and_strings(text)
        require(not MARKERS.search(clean), "review marker in " + path)
        imports = re.findall(r"(?m)^import ([\w.]+)$", clean)
        require(len(imports) == len(re.findall(r"(?m)^\s*(?:(?:meta|private|public) +)*import\b", text)),
                "unparsed import in " + path)
        edges[m] = set()
        for name in imports:
            if name.split(".")[0] in {"Lean", "Init", "Std", "Mathlib"}:
                external.add(name)
            else:
                require(name in paths, "missing import " + name)
                edges[m].add(name)

    def closure(root):
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(edges[name])
        return seen

    verification = closure("ECSolve.Verification")
    spec = closure("ECSolve.Specification")
    require(len(spec) == 50 and spec < verification, "specification imports")
    main = closure("ECSolve")
    full = set(paths) - {"Audit", "Examples", "SlowExamples", "Expected", "Links"}
    require(verification < main < full and [len(verification), len(main), len(full)] == [506, 508, 522],
            "import scopes")
    require(closure("Examples") - {"Examples"} <= main, "example dependencies")
    hashes = manifest_lines(PROJECT / "checks/logs/modules.sha256")
    require(hashes == {paths[m]: sha(files[paths[m]]) for m in verification}, "export inputs")
    print("Lean text scan: 527 files, zero unmasked marker hits,", len(external), "external import names")
    print("Local imports including root: Specification 50, Verification 506, ECSolve 508, full 522")
    return paths, code, main, full


def statement_text(code):
    text = code["ECSolve.Verification"]
    expected = code["Expected"]
    for name, body in (("elliptic_discrete_logarithm", "SearchAt"),
                       ("order_and_logarithm", "OrderAndSearchAt")):
        require(f"theorem {name} : ∃ c : ℝ, 0 < c ∧ {body} c := by" in text, name)
    for label, root in (("search", "elliptic_discrete_logarithm"), ("single", "single_tape")):
        head = text.split("theorem " + root + " :", 1)[1].split(":= by", 1)[0]
        body = expected.split("def " + label + " : Prop :=", 1)[1]
        body = re.split(r"\n(?:def |end )", body, maxsplit=1)[0]
        require(body.split() == head.split(), "header mismatch " + label)
        require(f"theorem {label} : Expected.{label} := ECSolve.{root}" in code["Links"], label)
    print("Source text: search and single_tape headings match Expected after whitespace splitting")


def audit_rows(log, wanted, counts):
    rows = re.findall(r"(?m)^Module audit (\S+) (\d+) constants (\d+) theorem entries$", log)
    require(len(rows) == len(wanted) and {r[0] for r in rows} == wanted, "module audit names")
    n, c, t = len(rows), sum(int(r[1]) for r in rows), sum(int(r[2]) for r in rows)
    require((c, t) == counts, "audit totals")
    require(f"Kernel declaration audit passed for {n} modules, {c} constants, {t} theorem entries"
            in log, "recorded totals")
    print("Archived audit totals recomputed:", n, "modules,", c, "constants,", t, "theorem entries")


def log_checks(files, paths, main, full):
    build = files["verification/build-all.txt"].decode()
    audit_rows(files["verification/audit.txt"].decode(), main, (22000, 15442))
    audit_rows(build, full, (22294, 15653))
    prepended = "".join(f"import {name}\n" for name in sorted(full - main)).encode()
    expected = {name: sha((prepended if name == "ECSolve" else b"") + files[paths[name]])
                for name in full}
    entries = re.findall(r"(?m)^ *(\d+)/522 (\S+) ([a-f0-9]{64})$", build)
    require([int(i) for i, _, _ in entries] == list(range(1, 523)), "build numbering")
    require(expected == {m: h for _, m, h in entries}, "full build source digests")
    axioms = files["verification/axioms.txt"].decode().splitlines()
    require(axioms == build.splitlines()[525:543] and len(set(axioms)) == 18, "named axiom records")
    require(all(s.endswith(" depends on axioms: [propext, Classical.choice, Quot.sound]")
                for s in axioms), "recorded axiom names")
    for root in ["elliptic_discrete_logarithm", "order_and_logarithm", "single_tape"]:
        require(any(s.startswith("'ECSolve." + root + "' ") for s in axioms), root)
    for stem, count in (("raw", 81087), ("linked", 81097)):
        log = files[f"checks/logs/{stem}.log"].decode()
        require(f"Checked {count} declarations with no errors" in log, stem)
        require("Axioms Classical.choice, Quot.sound, propext" in log, stem)
        statuses = re.findall(r"(?m)^exit_status (\d+)$", log)
        require(statuses == ["0"] * 5, "archived exit statuses " + stem)
        config = "checks/nanoda" + ("-linked" if stem == "linked" else "") + ".json"
        settings = json.loads(files[config])
        require(settings["unpermitted_axiom_hard_error"] is True and
                settings["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"], config)
        recorded = manifest_lines(PROJECT / f"checks/logs/{stem}-exports.sha256")
        for key, tag in (("statement", "Exact prefix"), ("solve", "Proof")):
            h = recorded[f"artifacts/{key}.ndjson"]
            require(re.search(rf"(?m)^{tag} [0-9]+ bytes {h}$", log), "export metadata " + key)
    print("Archive records: 522 build digests, 18 named axiom lists and two export logs consistent")


def fixed_gaussian_examples():
    """Independent values for fixed inputs, using elementary convergent series."""
    def atan_partial(d, last):
        return sum(F((-1)**k, (2*k + 1) * d**(2*k + 1)) for k in range(last + 1))

    # Machin's formula and consecutive alternating partial sums.
    p0 = 16*atan_partial(5, 11) - 4*atan_partial(239, 10)
    p1 = 16*atan_partial(5, 10) - 4*atan_partial(239, 11)
    require(3 < p0 < p1 < 4, "pi bounds")

    def exp_partial(x, last):
        total = term = F(1)
        for k in range(1, last + 1):
            term *= -x / k
            total += term
        return total

    # Enclose u = exp(-pi) using exp(-pi/4)^4. Round outwards.
    a, b = F(43213918263, 10**12), F(43213918264, 10**12)
    low, high = exp_partial(p1/4, 21), exp_partial(p0/4, 20)
    require(0 < low < high and a < low**4 < high**4 < b < F(1, 20), "Gaussian unit")
    tail = 2 * F(1, 20)**9 * F(20, 19)
    # Even and odd integer subsums. The omitted absolute mass is at most tail.
    even = (1 + 2*a**4, 1 + 2*b**4 + tail)
    odd = (2*a, 2*b + tail)
    mass = (1 + 2*a + 2*a**4, 1 + 2*b + 2*b**4 + tail)
    alt = (even[0] - odd[1], even[1] - odd[0])

    def report(label, *intervals):
        # Use the L1 bound on complex error. All arithmetic stays rational.
        centers = [round((lo + hi) * 2**31) for lo, hi in intervals]
        err = sum(max(abs(F(c, 2**32) - lo), abs(F(c, 2**32) - hi))
                  for c, (lo, hi) in zip(centers, intervals, strict=True))
        require(all(lo <= hi for lo, hi in intervals) and err < F(1, 2**30), label)
        print(label, "dyadic numerator(s)", *centers, "over 2^32, error < 2^-30")
        return centers

    # A = [1], center 0, phases 0, n/2, n^2/4.
    x = report("unit", mass)
    y = report("alternating", alt)
    z = report("quarter-turn", even, odd)
    require(x[0] > 2**32 > y[0] > 0 and z[0] > 2**32 and z[1] > 0, "phase signs")
    # Center 1/2 with phase n/2. Reflection pairs have identical lengths.
    for n in range(-32, 33):
        m = 1-n
        require((2*n-1)**2 == (2*m-1)**2 and n % 2 != m % 2 and m != n, "reflection")
    print("half-shift: 65 reflection checks, exact cancellation by pairing")
    # A = [[1,1],[1,2]]. The preimage of the five-by-five square is in this box.
    box = {(i, j) for i in range(-4, 5) for j in range(-2, 3)}
    square = {(r, s) for r in range(-2, 3) for s in range(-2, 3)}
    image = {(i+j, j) for i, j in box}
    require(square <= image and len(image) == len(box), "shear coverage")
    exponents = [i*i + 2*i*j + 2*j*j for i, j in box]
    require(sorted(exponents) == sorted(r*r + s*s for r, s in image), "shear lengths")
    partial = sum(a**k for k in exponents)
    require(mass[0]**2 <= partial <= mass[1]**2, "box mass")
    report("rank-two shear", (partial, mass[1]**2))


def negative_controls(files, code, basic):
    """Ensure that three in-memory perturbations are rejected for the expected reason."""
    def reject(check, reason):
        try:
            check()
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected rejection {exc}")
        else:
            raise ValueError("missed negative control " + reason)

    changed = dict(code)
    changed["Expected"] = changed["Expected"].replace("0 < c", "0 ≤ c", 1)
    reject(lambda: statement_text(changed), "header mismatch search")
    rows = files["verification/audit.txt"].decode().replace(" 9 constants ", " 10 constants ", 1)
    reject(lambda: audit_rows(rows, basic, (22000, 15442)), "audit totals")
    altered = dict(files)
    path = "certified/ECSolve.lean"
    altered[path] += b"\nexample : True := by sorry\n"
    reject(lambda: source_scan(altered), "review marker in " + path)
    print("Negative controls rejected: changed header, changed count, inserted proof placeholder")


def main():
    tree = ast.parse(Path(__file__).read_bytes())
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "optimization-sensitive check")
    manuscript()
    files = release_files()
    paths, code, basic, full = source_scan(files)
    statement_text(code)
    log_checks(files, paths, basic, full)
    negative_controls(files, code, basic)
    fixed_gaussian_examples()
    print("PASS for provenance, static lint, archived records and fixed Gaussian values only")
    print("NO VERDICT on proof validity, ECDLP, Proposition 3.2, Lemmas 4.1/6.1 or complexity bounds")


if __name__ == "__main__":
    main()
