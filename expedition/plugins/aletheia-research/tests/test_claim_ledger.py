#!/usr/bin/env python3
"""Claim ledger: states, planted faults (tampered file, missing run, ...), append-only rows, doctor check (R4-safe)."""
from __future__ import annotations

from contextlib import closing, redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import claim_ledger as cl
import runtime_doctor as doctor


def equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def contains(text: str, part: str) -> None:
    if part not in text:
        raise AssertionError(f"{part!r} not in {text!r}")


class ClaimLedgerTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="claims ?#")  # URI metacharacters must survive in the path.
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = self.root / "cartography" / "ledger.sqlite"
        self.artifact = self.root / "out" / "proof.txt"
        self.artifact.parent.mkdir()
        self.artifact.write_text("bound = 7/3\n", encoding="utf-8")

    def cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            rc = cl.main([args[0], "--db", str(self.db), "--root", str(self.root), *args[1:]])
        return rc, out.getvalue()

    def record(self, claim: str = "C1", run: str = "R1", *extra: str) -> None:
        rc, out = self.cli("record", "--claim", claim, "--statement", f"statement of {claim}", "--run", run, *extra)
        if rc != 0:
            raise AssertionError(out)

    def good(self, claim: str = "C1", run: str = "R1") -> None:
        self.record(claim, run, "--rc", "0", "--command", f"python3 {Path.home()}/x.py", "--artifact", str(self.artifact),
                    "--decoy", "pass", "--perturbation", "pass", "--geomean", "0.784210")

    def refused(self, part: str, *args: str) -> None:
        rc, out = self.cli(*args)
        equal(rc, 2)
        contains(out, part)

    def state(self, *args: str) -> tuple[int, dict]:
        rc, out = self.cli("verify", "--json", *args)
        rows = json.loads(out)["claims"]
        equal(len(rows), 1)
        return rc, rows[0]

    def test_intact_evidence_is_verified(self) -> None:
        self.good()
        rc, row = self.state()
        equal((rc, row["state"], row["problems"], row["decoy_passed"], row["smoothed_slice_geomean"], row["artifacts"]),
              (0, "VERIFIED", [], True, "0.784210", 1))
        with closing(sqlite3.connect(self.db)) as conn:
            equal(conn.execute("SELECT path FROM artifacts").fetchall(), [("out/proof.txt",)])
            equal(conn.execute("SELECT command FROM runs").fetchall(), [("python3 ~/x.py",)])
        rc, out = self.cli("summary")
        equal((rc, out.strip()), (0, "[claim-ledger] mode=quick verified=1 ungated=0 failed=0"))

    def test_planted_tampered_artifact(self) -> None:
        self.good()
        before = self.artifact.stat()
        self.artifact.write_text("bound = 8/3\n", encoding="utf-8")  # Same length.
        for mode in ((), ("--quick",)):
            rc, row = self.state(*mode)
            equal((rc, row["state"], row["problems"]), (1, "FAILED", ["HASH_MISMATCH out/proof.txt"]))
        # With the old mtime restored only the full check sees it, as documented.
        os.utime(self.artifact, ns=(before.st_atime_ns, before.st_mtime_ns))
        equal(self.state("--quick")[1]["state"], "VERIFIED")
        equal(self.state()[1]["problems"], ["HASH_MISMATCH out/proof.txt"])

    def test_compound_plus_ids_are_accepted(self) -> None:
        claim, run = "LPI-324b+325b-GPU-V2", "rerun+lpi324b+325b-v2"
        self.good(claim, run)
        rc, row = self.state()
        equal((rc, row["claim"], row["run"], row["state"]), (0, claim, run, "VERIFIED"))
        equal(self.cli("summary")[1].strip(), "[claim-ledger] mode=quick verified=1 ungated=0 failed=0")

    def test_a_touched_but_unchanged_artifact_stays_verified(self) -> None:
        self.good()
        os.utime(self.artifact, (1, 1))
        equal(self.state("--quick")[1]["state"], "VERIFIED")

    def test_planted_missing_run_until_it_is_recorded(self) -> None:
        self.record("C1", "R-never")
        rc, row = self.state()
        equal((rc, row["state"], row["problems"]), (1, "FAILED", ["MISSING_RUN R-never"]))
        self.good("C1", "R-never")
        equal(self.state()[1]["state"], "VERIFIED")

    def test_other_planted_faults(self) -> None:
        cases = {
            "RUN_FAILED rc=3": ("--rc", "3", "--artifact", str(self.artifact)), "NO_ARTIFACT": ("--rc", "0"),
            "DECOY_FAILED": ("--rc", "0", "--artifact", str(self.artifact), "--decoy", "fail", "--perturbation", "pass"),
            "PERTURBATION_FAILED": ("--rc", "0", "--artifact", str(self.artifact), "--decoy", "pass", "--perturbation", "fail"),
        }
        for number, (problem, args) in enumerate(cases.items()):
            self.record(f"C{number}", f"R{number}", *args)
            rc, row = self.state("--claim", f"C{number}")
            equal((rc, row["state"], row["problems"]), (1, "FAILED", [problem]))
        self.good("gone", "R-gone")
        self.artifact.unlink()
        equal(self.state("--claim", "gone")[1]["problems"], ["MISSING_ARTIFACT out/proof.txt"])
        self.artifact.mkdir()
        equal(self.state("--claim", "gone", "--quick")[1]["problems"], ["MISSING_ARTIFACT out/proof.txt"])

    def test_missing_gates_are_visible_and_can_be_required(self) -> None:
        self.record("C1", "R1", "--rc", "0", "--artifact", str(self.artifact), "--decoy", "pass")
        rc, row = self.state()
        equal((rc, row["state"], row["perturbation_passed"]), (0, "UNGATED", None))
        rc, row = self.state("--require-gates")
        equal((rc, row["state"], row["problems"]), (1, "FAILED", ["UNGATED perturbation_passed"]))
        self.record("C1", "R1", "--perturbation", "pass")  # A gate that ran later can be added.
        rc, row = self.state("--require-gates")
        equal((rc, row["state"], row["decoy_passed"]), (0, "VERIFIED", True))

    def test_the_latest_cited_run_decides(self) -> None:
        self.good("C1", "R1")
        self.record("C1", "R2", "--rc", "1")
        equal(self.state()[1]["problems"], ["RUN_FAILED rc=1", "NO_ARTIFACT"])
        self.artifact.write_text("bound = 5/2\n", encoding="utf-8")
        self.good("C1", "R3")
        rc, row = self.state()
        equal((rc, row["run"], row["state"]), (0, "R3", "VERIFIED"))

    def test_records_cannot_be_rewritten(self) -> None:
        self.good()
        self.good()  # Repeating the same record is a no-op.
        self.refused("different statement", "record", "--claim", "C1", "--statement", "something stronger", "--run", "R1")
        self.refused("different decoy_passed", "record", "--claim", "C1", "--run", "R1", "--decoy", "fail")
        self.artifact.write_text("bound = 9/3\n", encoding="utf-8")
        self.refused("different artifacts", "record", "--claim", "C1", "--run", "R1", "--rc", "0", "--command", f"python3 {Path.home()}/x.py",
                     "--artifact", str(self.artifact))
        with closing(sqlite3.connect(self.db)) as conn:
            equal([conn.execute(f"SELECT count(*) FROM {t}").fetchone()[0] for t in cl.TABLES], [1, 1, 1, 1])
            for table, column in (("claims", "statement"), ("runs", "rc"), ("artifacts", "sha256"), ("evidence", "decoy_passed")):
                for sql in (f"UPDATE {table} SET {column} = 0", f"DELETE FROM {table}"):
                    with self.assertRaisesRegex(sqlite3.Error, "append-only"):
                        conn.execute(sql)

    def test_bad_input_leaves_nothing_behind(self) -> None:
        self.good()
        base = ("record", "--claim", "C2", "--run", "R2")
        self.refused("needs --statement", *base)
        self.refused("need --rc", *base, "--statement", "s", "--artifact", str(self.artifact))
        self.refused("cannot hash", *base, "--statement", "s", "--rc", "0", "--artifact", str(self.root / "nope"))
        self.refused("cannot hash", *base, "--statement", "s", "--rc", "0", "--artifact", str(self.root))
        self.refused("invalid claim ID", "record", "--claim", "a b", "--statement", "s", "--run", "R2")
        for value in ("1.01", "nan", "-0.1", "1e-1"):
            self.refused("--geomean", *base, "--statement", "s", f"--geomean={value}")
        self.refused("unknown claim", "verify", "--claim", "C2")
        equal(json.loads(self.cli("verify", "--json")[1])["counts"], {"VERIFIED": 1, "UNGATED": 0, "FAILED": 0})

    def test_reading_creates_nothing_and_foreign_files_are_refused(self) -> None:
        self.refused("cannot", "verify")
        equal(self.db.exists(), False)
        self.db.parent.mkdir()
        with closing(sqlite3.connect(self.db)) as conn:
            conn.execute("CREATE TABLE other (x)")
            conn.commit()
        self.refused("not a claim ledger", "record", "--claim", "C1", "--statement", "s", "--run", "R1")
        self.db.write_bytes(b"not a database, but long enough to be read as one" * 40)
        self.refused("not a database", "verify")

    def test_doctor_reports_broken_claims(self) -> None:
        def run() -> tuple[int, dict]:
            out = io.StringIO()
            with redirect_stdout(out):
                rc = doctor.main(["claims", "--claims-db", str(self.db), "--json"])
            return rc, json.loads(out.getvalue())

        equal(run(), (0, {"schema": doctor.SCHEMA, "claims": {"present": False, "counts": {}, "problems": []}, "status": "OK"}))
        elsewhere = Path(tempfile.mkdtemp(prefix="claims_abs_", dir=self.root)) / "a.txt"
        elsewhere.write_text("x", encoding="utf-8")
        # The doctor uses the default root; an artifact outside it is stored by absolute path.
        cl.record(self.db, Path("/nonexistent"), "C1", "R1", statement="s", rc=0, artifacts=[str(elsewhere)])
        equal((run()[0], run()[1]["claims"]["counts"]), (0, {"VERIFIED": 0, "UNGATED": 1, "FAILED": 0}))
        elsewhere.write_text("y", encoding="utf-8")
        rc, report = run()
        equal((rc, report["status"], len(report["claims"]["problems"])), (1, "PROBLEM", 1))
        contains(report["claims"]["problems"][0], "HASH_MISMATCH")
        self.db.write_bytes(b"garbage" * 200)
        rc, report = run()
        equal(rc, 1)
        contains(report["claims"]["problems"][0], "claim ledger:")


if __name__ == "__main__":
    unittest.main()
