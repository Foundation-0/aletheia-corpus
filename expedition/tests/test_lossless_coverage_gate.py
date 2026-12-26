"""Unit and real EIM-1 CLI regressions. Source files are read as text."""
import ast
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / "scripts/lossless_coverage_gate.py"
SPRINT = ROOT / "scratch/sprint_dec24"
DEEP = SPRINT / "eim1_opus56_analysis"
CODING = ROOT.parent / "math0-sparse-event-coding-bounds" / "sparse_event_coding_bounds"
BLOG_ROOT = SPRINT / "math0_eim1_blog_wt" / "content"
BLOG = BLOG_ROOT / "blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md"


def gate(*args):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    result = subprocess.run(
        [sys.executable, *flags, str(GATE), *map(str, args)],
        capture_output=True, text=True, timeout=15,
    )
    return result


class GateTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.ledger = self.root / "T0_CLAIMS_LEDGER.jsonl"

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def json_file(self, name, payload):
        return self.write(name, json.dumps(payload))

    def harvest(self, *sources, extra=()):
        result = gate("harvest", "--sources", *sources, "--out", self.ledger, *extra)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, "")
        return [json.loads(line) for line in self.ledger.read_text(encoding="utf-8").splitlines()]

    def check(self, *downstream, expected, extra=()):
        result = gate("check", "--ledger", self.ledger, "--downstream", *downstream, "--json", *extra)
        self.assertEqual(result.returncode, expected, result.stderr or result.stdout[:1000])
        self.assertEqual(result.stderr, "")
        return json.loads(result.stdout)

    def test_production_has_no_assert_statements(self):
        tree = ast.parse(GATE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_harvest_literals_and_provenance(self):
        lean = self.write("Primary.lean", (
            '/- -- nested comment opener "/-" closes here "-/" -/\n'
            'private theorem carry (x : Nat) :\n  x = x := by rfl\n'
            '/- /- lemma fake : True := trivial -/ theorem hidden : True -/\n'
            'lemma «special name» : "theorem fake" = "theorem fake" := rfl\n'
            'theorem from_branches : Bool → Bool\n  | b => b\n'
        ))
        md = self.write("raw.md", (
            "<!-- $$ ghost = 1 $$ -->\n$$ q = 2 "+r"\tag{a}"+" $$\n"
            "Equation 2: r = 3\n> **MECHANISM:** rotor: p = 4\n"
            "Metric | Value\n--- | ---\nexact metric | 5\n"
        ))
        results = self.write("RUN_RESULTS.json", '{\n  "verifiedClaims": ["identity"],\n  "candidate_formula": "no"\n}')
        verifier = self.write("verify.py", 'raise RuntimeError("must never run")\né = 2; check("exact.test", é == 2)\n')
        receipt = self.write("RUN_RECEIPT.md", "$$ skipped = 9 $$\n")
        rows = self.harvest(lean, md, results, verifier, receipt)
        self.assertEqual(Counter(r["kind"] for r in rows), {
            "lean": 3, "equation": 2, "mechanism": 1, "table_row": 1, "json_key": 1, "python_check": 1,
        })
        by_name = {row["name"]: row for row in rows}
        self.assertEqual(by_name["carry"]["snippet"], "(x : Nat) :\n  x = x")
        self.assertEqual(by_name["carry"]["line"], 2)
        self.assertIn('"theorem fake"', by_name["«special name»"]["snippet"])
        self.assertEqual(by_name["verifiedClaims"]["line"], 2)
        self.assertEqual(by_name["exact.test"]["line"], 2)
        self.assertEqual(by_name["exact.test"]["snippet"], 'check("exact.test", é == 2)')
        self.assertEqual(len({r["claim_id"] for r in rows}), len(rows))
        for row in rows:
            self.assertTrue(row["t0_provenance"])
            self.assertEqual(row["source_sha256"], sha256(Path(row["source_file"]).read_bytes()).hexdigest())
        original = self.ledger.read_bytes()
        self.harvest(self.root, lean)
        self.assertEqual(self.ledger.read_bytes(), original)

    def test_harvest_all_eight_lean_declaration_kinds(self):
        lean = self.write("Kinds.lean", (
            'theorem th_one : True := trivial\n'
            'lemma lem_one : True := trivial\n'
            'def def_one : Nat := 1\n'
            'abbrev abbrev_one := Nat\n'
            'structure StructOne where\n  field : Nat\n'
            'inductive IndOne where\n  | mk : Nat -> IndOne\n'
            'class ClassOne where\n  val : Nat\n'
            'instance instOne : ClassOne where\n  val := 1\n'
        ))
        rows = self.harvest(lean)
        by_name = {row["name"]: row for row in rows}
        expected = {
            "th_one": "theorem", "lem_one": "lemma", "def_one": "def",
            "abbrev_one": "abbrev", "StructOne": "structure",
            "IndOne": "inductive", "ClassOne": "class", "instOne": "instance",
        }
        self.assertEqual({name: row["decl_kind"] for name, row in by_name.items()}, expected)
        self.assertTrue(all(row["kind"] == "lean" for row in rows))
        self.assertEqual(by_name["th_one"]["claim_id"],
                         sha256(f'{json.dumps([str(lean), "lean", "th_one", [":", "True"]])}\n0'.encode()).hexdigest()[:24])

    def test_harvest_axiom_and_opaque_declaration_kinds(self):
        lean = self.write("AxiomOpaque.lean", (
            'axiom ax_one : True\n'
            'opaque op_one : Nat := 1\n'
        ))
        old_umask = os.umask(0o077)
        try:
            rows = self.harvest(lean)
        finally:
            os.umask(old_umask)
        by_name = {row["name"]: row for row in rows}
        self.assertEqual({name: row["decl_kind"] for name, row in by_name.items()},
                         {"ax_one": "axiom", "op_one": "opaque"})
        self.assertEqual({name: row["line"] for name, row in by_name.items()},
                         {"ax_one": 1, "op_one": 2})
        self.assertEqual(by_name["op_one"]["snippet"], ": Nat")
        self.assertTrue(all(row["kind"] == "lean" for row in rows))
        self.assertEqual(stat.S_IMODE(self.ledger.stat().st_mode), 0o644)

    def test_written_ledger_has_mode_0644(self):
        source = self.write("raw.md", "$$ x = 1 $$")
        old_umask = os.umask(0o077)
        try:
            self.harvest(source)
        finally:
            os.umask(old_umask)
        self.assertEqual(stat.S_IMODE(self.ledger.stat().st_mode), 0o644)

    def test_stable_ids_after_line_insert_and_distinct_repeated_claims(self):
        md = self.write("raw.md", "$$ x = 1 $$\n$$ x = 1 $$\n")
        first = self.harvest(md)
        self.assertNotEqual(first[0]["claim_id"], first[1]["claim_id"])
        md.write_text("Heading\n\n" + md.read_text())
        second = self.harvest(md)
        self.assertEqual([r["claim_id"] for r in first], [r["claim_id"] for r in second])
        self.assertEqual([r["line"] for r in second], [3, 4])

    def test_conservation_fixture_shipped_linked_deferred(self):
        source = self.write("raw.md", "CLAIM: named_identity\n$$ x = 2 $$\n$$ y = 3 $$\n")
        rows = self.harvest(source)
        account = self.json_file("ACCOUNTING.json", {
            rows[0]["claim_id"]: {"status": "SHIPPED_VERBATIM"},
            rows[1]["claim_id"]: {"status": "LINKED_WITH_FORMULA"},
            rows[2]["claim_id"]: {"status": "EXPLICITLY_DEFERRED", "reason": "Follow-up appendix"},
        })
        post = self.write("post.md", "See `named_identity` and [source](raw.md#formula). $$ x=2 $$\n")
        report = self.check(post, expected=0, extra=("--accounting", account, "--require-t0-provenance"))
        self.assertEqual((report["PUBLISHED_MATCHED"], report["EXPLICITLY_ACCOUNTED"], report["SILENTLY_DROPPED"]),
                         (2, 1, 0))
        post.write_text("named_identity\n")
        report = self.check(post, expected=1, extra=("--accounting", account))
        self.assertEqual(report["silently_dropped"][0]["claim_id"], rows[1]["claim_id"])

    def test_drops_wrong_order_hidden_content_and_identifier_prefix(self):
        rows = self.harvest(self.write("raw.md", "THEOREM: wait_bound\n$$ a = b + c $$\n"))
        post = self.write("post.html", "wait_bound_extra <!-- wait_bound --> <script>wait_bound</script> a = c + b")
        report = self.check(post, expected=1)
        self.assertEqual({r["claim_id"] for r in report["silently_dropped"]}, {r["claim_id"] for r in rows})
        post.write_text("<code>wait_bound</code><p>a=b+c</p>")
        self.assertEqual(self.check(post, expected=0)["PUBLISHED_MATCHED"], 2)

    def test_invalid_accounting_is_fail_closed_even_for_published_claim(self):
        rows = self.harvest(self.write("raw.md", "$$ x = 3 $$\n"))
        post = self.write("post.md", "x=3")
        for status in ("DEFERRED", "OUT_OF_SCOPE", "EXPLICITLY_DEFERRED", "invented"):
            with self.subTest(status=status):
                claim_id = rows[0]["claim_id"]
                account = self.json_file("account.json", {claim_id: {"status": status, "reason": "  "}})
                report = self.check(post, expected=1, extra=("--accounting", account))
                self.assertIn(claim_id, report["accounting_errors"])
        account = self.json_file("account.json", {"unknown": {"status": "QUEUED"}})
        self.assertEqual(self.check(post, expected=1, extra=("--accounting", account))["accounting_errors"],
                         {"unknown": "unknown claim_id"})

    def test_receipts_and_summaries_do_not_satisfy_provenance(self):
        receipt = self.write("TASK_RECEIPT.md", "$$ x=2 $$")
        summary = self.write("SUMMARY.md", "$$ y=3 $$")
        self.assertEqual(self.harvest(receipt), [])
        rows = self.harvest(receipt, summary, extra=("--include-receipts",))
        self.assertEqual(len(rows), 2)
        self.assertTrue(all(not row["t0_provenance"] for row in rows))
        post = self.write("post.md", "x=2 and y=3")
        self.assertTrue(self.check(post, expected=1, extra=("--require-t0-provenance",))["missing_t0_provenance"])

    def test_brief_receipt_only_and_primary_sources(self):
        receipt = "See [receipt](RUN%5FRECEIPT.md).\n"
        for suffix, rc in (
            ("<!-- Proof.lean -->", 1), ("`summary/Proof.lean`", 1),
            ("`Proof.lean:42`", 0), ("[check](raw/check.py)", 0),
            ("[record](RAW_RESULTS.json)", 0), ("![raw](capture.png)", 0),
            ("`T0_CLAIMS_LEDGER.jsonl`", 0),
        ):
            with self.subTest(suffix=suffix):
                brief = self.write("brief.md", receipt + suffix)
                result = gate("check-brief", brief)
                self.assertEqual(result.returncode, rc)
                self.assertEqual(result.stderr, "")
        brief = self.write("brief.md", receipt)
        result = gate("check-brief", brief, "--warn-only")
        self.assertEqual(result.returncode, 0)
        self.assertIn("WARNING", result.stdout)

    def test_invalid_harvest_does_not_replace_existing_ledger(self):
        self.harvest(self.write("raw.md", "$$ x = 1 $$"))
        saved = self.ledger.read_bytes()
        malformed = self.write("RUN_RESULTS.json", '{"verified": true, "verified": false}')
        result = gate("harvest", "--sources", malformed, "--out", self.ledger)
        self.assertEqual(result.returncode, 2)
        self.assertIn("duplicate JSON key", result.stderr)
        self.assertEqual(self.ledger.read_bytes(), saved)

    def test_ledger_duplicate_and_conflicting_records(self):
        rows = self.harvest(self.write("raw.md", "$$ x = 1 $$"))
        record = json.dumps(rows[0]) + "\n"
        post = self.write("post.md", "x=1")
        self.ledger.write_text(record * 2)
        self.assertEqual(self.check(post, expected=0)["PUBLISHED_MATCHED"], 1)
        self.ledger.write_text(record + json.dumps(dict(rows[0], line=2)) + "\n")
        result = gate("check", "--ledger", self.ledger, "--downstream", post)
        self.assertEqual(result.returncode, 2)
        self.assertIn("conflicting claim_id", result.stderr)

    def test_telemetry_counts_paired_unpaired_and_dropped(self):
        root = self.root / "scan"
        root.mkdir()
        self.assertEqual(gate("telemetry", "--root", root).stdout.strip(), "n/a ledgers=0 unpaired=0")
        post = self.write("scan/paired/post.md", "unrelated")
        self.ledger = post.parent / self.ledger.name
        self.harvest(self.write("raw.md", "$$ x = 1 $$"))
        self.write("scan/unpaired/T0_CLAIMS_LEDGER.jsonl", "")
        self.json_file("scan/paired/CONSERVATION_SPEC.json", {"downstream": ["post.md"]})
        original = self.ledger.read_bytes()
        self.assertEqual(gate("telemetry", "--root", root).stdout.strip(), "DROPPED:1 ledgers=2 unpaired=1")
        post.write_text("x=1")
        self.assertEqual(gate("telemetry", "--root", root).stdout.strip(), "OK ledgers=2 unpaired=1")
        self.assertEqual(self.ledger.read_bytes(), original)
        self.json_file("scan/paired/CONSERVATION_SPEC.json", {"downstream": []})
        self.assertEqual(gate("telemetry", "--root", root).stdout.strip(), "unavailable ledgers=2 unpaired=1")

    @unittest.skipUnless(BLOG_ROOT.is_dir(), "live blog fixture directory absent")
    def test_eim1_primary_sources_and_live_blog_fail_closed(self):
        preferred = BLOG_ROOT / "blog-eim1-mathematical-patterns"
        downstream = sorted(p for p in preferred.rglob("*") if p.suffix in {".md", ".py", ".lean", ".html"} and p.is_file())
        if not downstream:
            downstream = [BLOG]
        sources = [
            *sorted(CODING.glob("*.lean")),
            DEEP / "Eim1DeepSynthesis.lean",
            DEEP / "Eim1Opus56Candidates.lean",
            SPRINT / "retro_eim1/retro_checks.py",
            SPRINT / "DAUGHTER_SITE_FORENSICS.md",
        ]
        rows = self.harvest(*sources)
        names = Counter(Path(row["source_file"]).name for row in rows)
        self.assertGreaterEqual(names["Eim1CodingBounds.lean"], 15)
        self.assertGreaterEqual(names["Eim1DeepSynthesis.lean"], 23)
        self.assertGreaterEqual(names["Eim1Opus56Candidates.lean"], 12)
        self.assertGreaterEqual(names["retro_checks.py"], 21)
        self.assertGreaterEqual(names["DAUGHTER_SITE_FORENSICS.md"], 57)
        self.assertTrue(all(row["t0_provenance"] for row in rows))
        self.assertIn("clock.pisano_16_144", {row["name"] for row in rows})
        report = self.check(*downstream, expected=1, extra=("--require-t0-provenance",))
        self.assertFalse(report["missing_t0_provenance"])
        self.assertGreater(report["SILENTLY_DROPPED"], 0)
        self.assertIn("fifo_conservation_drained", {row["name"] for row in report["silently_dropped"]})
        self.assertEqual(report["PUBLISHED_MATCHED"] + report["SILENTLY_DROPPED"], len(rows))
        account = self.json_file("ACCOUNTING.json", {
            row["claim_id"]: {"status": "DEFERRED", "reason": "Regression fixture for explicit disposition"}
            for row in report["silently_dropped"]
        })
        accounted = self.check(*downstream, expected=0, extra=("--require-t0-provenance", "--accounting", account))
        self.assertEqual(accounted["SILENTLY_DROPPED"], 0)
        self.assertEqual(accounted["EXPLICITLY_ACCOUNTED"], report["SILENTLY_DROPPED"])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(GateTests)
    result = unittest.TestResult()
    suite.run(result)
    for test, trace in result.failures + result.errors:
        print(f"FAIL {test.id()}\n{trace}", file=sys.stderr)
    failed = {str(test) for test, _ in result.failures + result.errors}
    if result.wasSuccessful():
        print(f"lossless_coverage_gate: {result.testsRun}/{result.testsRun} passed")
    else:
        print(f"lossless_coverage_gate: {len(failed)} failures across {result.testsRun} tests")
    sys.exit(0 if result.wasSuccessful() else 1)
