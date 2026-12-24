"""PCTW tomography verification suite: 3 positive bundles, 12 mutants, lexer hardening.

Pure stdlib, deterministic, no bare asserts (explicit check() counting).
Writes PCTW_TOMOGRAPHY_CERT.json next to this script.
"""

import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pctw_engine

TOTAL = 0
FAILURES = 0
FAILED_LABELS = []


def check(cond, label):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        FAILED_LABELS.append(label)


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def write_bundle(root, files):
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


def make_sha256sums(root, rels):
    lines = []
    for rel in sorted(rels):
        lines.append(sha256_text((root / rel).read_text(encoding="utf-8")) + "  " + rel)
    (root / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


def manifest_for(root, names, claims):
    witnesses = [{"path": n, "sha256": sha256_text((root / n).read_text(encoding="utf-8")), "claim_id": "w:" + n} for n in sorted(names)]
    return {"bundle": "pctw", "witnesses": witnesses, "claims": claims}


# ---------------- Positive bundle builders ----------------

def build_bundle_1(root):
    lean = (
        "-- Proof module. This comment mentions axiom foo : False and sorry.\n"
        "/- outer block comment with /- nested sorry -/ still a comment -/\n"
        "def theorem_helper := 1\n"
        "def sorry_count := 0\n"
        "\n"
        "theorem unit_identity : 1 + 1 = 2 := by\n"
        "  rfl\n"
        "\n"
        "theorem helper_theorem : theorem_helper = 1 := by\n"
        "  rfl\n"
        "\n"
        "lemma string_trap : String := \"sorry and axiom live inside this string\"\n"
        "\n"
        "theorem third : 2 + 2 = 4 := by rfl\n"
    )
    py = (
        "import json\n"
        "import hashlib\n"
        "from fractions import Fraction\n"
        "from pathlib import Path\n"
        "\n"
        "def load(path):\n"
        "    return json.loads(Path(path).read_text(encoding='utf-8'))\n"
        "\n"
        "def main():\n"
        "    return 0\n"
        "\n"
        "if __name__ == '__main__':\n"
        "    main()\n"
    )
    data = json.dumps({
        "identities": {"lhs": "1/3", "rhs_a": "1/6", "rhs_b": "1/6"},
        "count": 3,
        "items": [{"name": "x", "value": 7}],
    }, indent=2, sort_keys=True) + "\n"
    readme = (
        "# Bundle One\n"
        "\n"
        "Headline ratio: `ratio: 1/3` and theorem count `count: 3`.\n"
    )
    files = {"Proof.lean": lean, "verify.py": py, "data.json": data, "README.md": readme}
    write_bundle(root, files)
    make_sha256sums(root, list(files))
    claims = [
        {"claim_id": "c:count", "claim_type": "json_exact", "witness": "data.json", "json_path": "count", "expected": 3},
        {"claim_id": "c:item", "claim_type": "json_exact", "witness": "data.json", "json_path": "items[0].value", "expected": 7},
        {"claim_id": "c:frac", "claim_type": "json_fraction", "witness": "data.json", "json_path": "identities.lhs", "expected": "1/3"},
        {"claim_id": "c:lean", "claim_type": "lean_witness", "witness": "Proof.lean", "theorem_count": 4,
         "theorems": ["unit_identity", "helper_theorem", "string_trap", "third"], "pure_init": True},
        {"claim_id": "c:py", "claim_type": "python_witness", "witness": "verify.py", "stdlib_only": True, "deterministic": True},
        {"claim_id": "c:prose", "claim_type": "prose_binding", "witness": "README.md", "checks": [
            {"tag": "ratio:", "witness": "data.json", "json_path": "identities.lhs"},
            {"tag": "count:", "witness": "data.json", "json_path": "count"},
        ]},
        {"claim_id": "c:ident", "claim_type": "rational_identity", "witness": "data.json",
         "lhs": [{"path": "identities.lhs", "coeff": "1"}],
         "rhs": [{"path": "identities.rhs_a", "coeff": "1"}, {"path": "identities.rhs_b", "coeff": "1"}]},
    ]
    return manifest_for(root, list(files) + ["SHA256SUMS"], claims)


def build_bundle_2(root):
    data = json.dumps({
        "a": "1/3", "b": "2/3", "one": "1", "bound": "5/6", "den": "6",
    }, indent=2, sort_keys=True) + "\n"
    py = (
        "import json\n"
        "from fractions import Fraction\n"
        "\n"
        "def cert(path):\n"
        "    doc = json.loads(open(path, encoding='utf-8').read())\n"
        "    return Fraction(doc['a']) + Fraction(doc['b'])\n"
    )
    readme = "# Bundle Two\n\nSum: `sum: 1` and bound `bound: 5/6`.\n"
    files = {"cert.json": data, "cert_writer.py": py, "README.md": readme}
    write_bundle(root, files)
    make_sha256sums(root, list(files))
    claims = [
        {"claim_id": "c:a", "claim_type": "json_fraction", "witness": "cert.json", "json_path": "a", "expected": "1/3"},
        {"claim_id": "c:sum", "claim_type": "rational_identity", "witness": "cert.json",
         "lhs": [{"path": "a", "coeff": "1"}, {"path": "b", "coeff": "1"}],
         "rhs": [{"path": "one", "coeff": "1"}]},
        {"claim_id": "c:bound", "claim_type": "rational_identity", "witness": "cert.json",
         "lhs": [{"path": "bound", "coeff": "6"}, {"path": "one", "coeff": "-5"}],
         "rhs": [{"path": "den", "coeff": "0"}]},
        {"claim_id": "c:py", "claim_type": "python_witness", "witness": "cert_writer.py", "stdlib_only": True, "deterministic": True},
        {"claim_id": "c:prose", "claim_type": "prose_binding", "witness": "README.md", "checks": [
            {"tag": "sum:", "witness": "cert.json", "json_path": "one"},
            {"tag": "bound:", "witness": "cert.json", "json_path": "bound"},
        ]},
    ]
    return manifest_for(root, list(files) + ["SHA256SUMS"], claims)


def build_bundle_3(root):
    mod_a = (
        "/- module A -/\n"
        "theorem alpha : 1 = 1 := by rfl\n"
        "theorem beta : 2 = 2 := by rfl\n"
    )
    mod_b = (
        "-- module B; line comment with sorry token\n"
        "/- nested /- axiom -/ comment -/\n"
        "lemma gamma : 3 = 3 := by rfl\n"
    )
    data = json.dumps({"total_theorems": 3, "scale": "12", "lhs": "5/12", "part": "1/12"}, sort_keys=True, indent=2) + "\n"
    readme = "# Bundle Three\n\nTotal theorems: `total: 3`.\n"
    files = {"ModA.lean": mod_a, "ModB.lean": mod_b, "counts.json": data, "README.md": readme}
    write_bundle(root, files)
    make_sha256sums(root, list(files))
    claims = [
        {"claim_id": "c:moda", "claim_type": "lean_witness", "witness": "ModA.lean", "theorem_count": 2,
         "theorems": ["alpha", "beta"], "pure_init": True},
        {"claim_id": "c:modb", "claim_type": "lean_witness", "witness": "ModB.lean", "theorem_count": 1,
         "theorems": ["gamma"], "pure_init": True},
        {"claim_id": "c:total", "claim_type": "json_exact", "witness": "counts.json", "json_path": "total_theorems", "expected": 3},
        {"claim_id": "c:bound", "claim_type": "rational_identity", "witness": "counts.json",
         "lhs": [{"path": "lhs", "coeff": "12"}, {"path": "part", "coeff": "-60"}],
         "rhs": [{"path": "scale", "coeff": "0"}]},
        {"claim_id": "c:prose", "claim_type": "prose_binding", "witness": "README.md", "checks": [
            {"tag": "total:", "witness": "counts.json", "json_path": "total_theorems"},
        ]},
    ]
    return manifest_for(root, list(files) + ["SHA256SUMS"], claims)


BUILDERS = [("bundle1_full_proof", build_bundle_1), ("bundle2_fraction_cert", build_bundle_2), ("bundle3_multi_module_lean", build_bundle_3)]


# ---------------- Mutants ----------------

def mutant_report(mid, expected_codes, mutate):
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "bundle"
        root.mkdir()
        manifest = build_bundle_1(root)
        mutate(root, manifest)
        report = pctw_engine.audit_claim_bundle(root, manifest)
        codes = [f["code"] for f in report["findings"]]
        killed = (not report["passed"]) and all(c in codes for c in expected_codes)
        return {"id": mid, "expected_codes": list(expected_codes), "killed": killed,
                "codes_seen": sorted(set(codes))}


def edit_manifest_claim(manifest, claim_id, key, value):
    for c in manifest["claims"]:
        if c["claim_id"] == claim_id:
            c[key] = value


MUTANTS = [
    ("M01", ["SHA_MISMATCH"], lambda r, m: m["witnesses"][0].update(sha256="0" * 64)),
    ("M02", ["MISSING_WITNESS"], lambda r, m: (r / "data.json").unlink()),
    ("M03", ["PATH_TRAVERSAL"], lambda r, m: m["witnesses"].append({"path": "../outside.txt", "sha256": "0" * 64, "claim_id": "w:evil"})),
    ("M04", ["JSON_VALUE_MISMATCH"], lambda r, m: edit_manifest_claim(m, "c:count", "expected", 99)),
    ("M05", ["THEOREM_COUNT_MISMATCH"], lambda r, m: edit_manifest_claim(m, "c:lean", "theorem_count", 5)),
    ("M06", ["LEAN_FORBIDDEN_TOKEN"], lambda r, m: (r / "Proof.lean").write_text((r / "Proof.lean").read_text(encoding="utf-8") + "\ntheorem extra : True := by sorry\n", encoding="utf-8")),
    ("M07", ["LEAN_FORBIDDEN_TOKEN"], lambda r, m: (r / "Proof.lean").write_text((r / "Proof.lean").read_text(encoding="utf-8") + "\naxiom cheat : False\n", encoding="utf-8")),
    ("M08", ["LEAN_IMPORT_VIOLATION"], lambda r, m: (r / "Proof.lean").write_text("import Mathlib\n" + (r / "Proof.lean").read_text(encoding="utf-8"), encoding="utf-8")),
    ("M09", ["PY_BARE_ASSERT"], lambda r, m: (r / "verify.py").write_text((r / "verify.py").read_text(encoding="utf-8") + "\nx = 1\nassert x == 1\n", encoding="utf-8")),
    ("M10", ["PY_STDLIB_VIOLATION"], lambda r, m: (r / "verify.py").write_text("import numpy\n" + (r / "verify.py").read_text(encoding="utf-8"), encoding="utf-8")),
    ("M11", ["PY_NONDETERMINISM"], lambda r, m: (r / "verify.py").write_text((r / "verify.py").read_text(encoding="utf-8") + "\nimport datetime\n_ = datetime.datetime.now()\n", encoding="utf-8")),
    ("M12", ["PROSE_DRIFT", "RATIONAL_IDENTITY_FAIL"], lambda r, m: (
        (r / "README.md").write_text((r / "README.md").read_text(encoding="utf-8").replace("1/3", "2/3"), encoding="utf-8"),
        (r / "data.json").write_text((r / "data.json").read_text(encoding="utf-8").replace('"1/6"', '"1/5"', 1), encoding="utf-8"),
    )),
]


# ---------------- Lexer hardening ----------------

def lexer_hardening():
    results = []
    src_nested = "/- outer /- sorry axiom -/ still comment -/\ntheorem real_one : True := by trivial\n"
    stripped = pctw_engine.strip_lean_comments(src_nested)
    results.append(not any(pctw_engine._word_pattern(w).search(stripped) for w in pctw_engine.LEAN_FORBIDDEN_WORDS))
    results.append(pctw_engine.lean_theorem_names(stripped) == ["real_one"])
    src_line = "-- axiom foo : False\ntheorem t : True := by trivial\n"
    stripped = pctw_engine.strip_lean_comments(src_line)
    results.append(not pctw_engine._word_pattern("axiom").search(stripped))
    src_str = 'theorem s : String := "sorry"\n'
    stripped = pctw_engine.strip_lean_comments(src_str)
    results.append(not pctw_engine._word_pattern("sorry").search(stripped))
    src_ids = "def theorem_helper := 1\ndef sorry_count := 0\n"
    stripped = pctw_engine.strip_lean_comments(src_ids)
    results.append(pctw_engine.lean_theorem_names(stripped) == [])
    results.append(not pctw_engine._word_pattern("sorry").search(stripped))
    return all(results)


# ---------------- Main ----------------

def main():
    positive_results = []
    with tempfile.TemporaryDirectory() as td:
        for name, builder in BUILDERS:
            root = Path(td) / name
            root.mkdir()
            manifest = builder(root)
            report = pctw_engine.audit_claim_bundle(root, manifest)
            ok = report["passed"] and report["checks_failed"] == 0 and report["findings"] == []
            check(ok, "positive:" + name)
            positive_results.append({"bundle": name, "passed": report["passed"],
                                     "checks_total": report["checks_total"], "checks_failed": report["checks_failed"]})

    mutant_results = []
    for mid, expected, mutate in MUTANTS:
        res = mutant_report(mid, expected, mutate)
        check(res["killed"], "mutant:" + mid)
        mutant_results.append(res)

    lexer_ok = lexer_hardening()
    check(lexer_ok, "lexer_hardening")

    killed_count = sum(1 for r in mutant_results if r["killed"])
    cert = {
        "engine": "pctw_engine",
        "checks_total": TOTAL,
        "failures": FAILURES,
        "failed_labels": sorted(FAILED_LABELS),
        "positive_bundles_pass": all(p["passed"] and p["checks_failed"] == 0 for p in positive_results),
        "positive_bundles": positive_results,
        "mutant_kill_rate": "%d/%d" % (killed_count, len(mutant_results)),
        "mutants": mutant_results,
        "lexer_hardening_pass": lexer_ok,
        "finding_codes_verified": list(pctw_engine.FINDING_CODES),
    }
    cert_path = Path(__file__).resolve().parent / "PCTW_TOMOGRAPHY_CERT.json"
    cert_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("PCTW RESULT checks=%d failures=%d cert_sha256=%s" % (TOTAL, FAILURES, sha256_text(cert_path.read_text(encoding="utf-8"))))
    return 0 if FAILURES == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
