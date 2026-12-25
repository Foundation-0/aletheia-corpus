#!/usr/bin/env python3
"""Exercise Savant cadence through the sync CLI and re-anchor receipt."""

import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


def load_script(name):
    script = Path(__file__).resolve().parents[1] / "scripts" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


sync = load_script("kaizen_mechanical_sync")
reanchor = load_script("reanchor_receipt")
scanner = load_script("kaizen_session_scanner")
LAST = "2026-12-25T17:45:00Z"
NOW = "2026-12-26T01:02:03Z"
DUE = "[SAVANT-SWEEP-DUE] 10/10 -> run ext_worker_run.py --cli opencode --model opencode-go/subq-savant-1.5 --sweep-4m"


class SavantCadenceTest(unittest.TestCase):
    def setUp(self):
        stack = self.enterContext(contextlib.ExitStack())
        self.exp = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        self.watermark = self.exp / "cartography" / "kaizen_watermark.json"
        self.watermark.parent.mkdir()
        self.watermark.write_text(json.dumps({"last_savant_sweep_utc": LAST, "board_seq": 42}))
        self.receipt = self.exp / "sweep.md"
        self.receipt.write_bytes(b"completed sweep\n")
        stack.enter_context(patch.dict(os.environ, {"XDG_CACHE_HOME": str(self.exp / "cache")}))
        stack.enter_context(patch.object(sync, "_utc_now_iso", return_value=NOW))
        stack.enter_context(patch.object(sync, "run_checks", return_value=(
            dict.fromkeys(("epistemic", "crystal", "diagnose", "autopeel"), "ok"),
            dict.fromkeys(("ep", "cr", "dx", "ap"), 0.0),
        )))
        stack.enter_context(patch.object(sync, "webidx_rag_step", return_value=("fresh", 0.0)))

    def run_sync(self, *args, expected=0):
        stdout, stderr = io.StringIO(), io.StringIO()
        cli = ["sync", "--expedition", str(self.exp), "--brain-dir", str(self.exp),
               "--projects-dir", str(self.exp), "--no-net", *args]
        with patch.object(sys, "argv", cli), contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            self.assertEqual(sync.main(), expected, stderr.getvalue())
        return stdout.getvalue()

    def test_increment(self):
        self.assertIn(f"savant_sweep: 1/10 (last={LAST})", self.run_sync())
        self.assertIn(f"savant_sweep: 2/10 (last={LAST})", self.run_sync())
        self.assertEqual(sync.load_watermark(self.exp)["compactions_since_savant_sweep"], 2)

    def test_dry_run(self):
        original = self.watermark.read_bytes()
        for args in ((), ("--mark-savant-sweep", str(self.receipt))):
            with self.subTest(args=args):
                self.assertIn(f"savant_sweep: 0/10 (last={LAST})", self.run_sync("--dry-run", *args))
                self.assertEqual(self.watermark.read_bytes(), original)
                self.assertFalse((self.exp / sync.MANIFEST_RELPATH).exists())

    def test_due_in_both_receipts(self):
        self.assertTrue(sync.pin_watermark(self.exp, {"compactions_since_savant_sweep": 8}))
        self.assertIn(f"savant_sweep: 9/10 (last={LAST})", self.run_sync().splitlines())
        self.assertIn(DUE, self.run_sync().splitlines())
        self.assertIn(DUE, reanchor.kaizen_delta_lines(self.exp))
        self.assertIn(DUE.replace("10/10", "11/10"), self.run_sync().splitlines())

    def test_scanner_preserves_cadence(self):
        self.run_sync()
        scanner.run_scan(watermark_file=self.watermark, skip_temp_scan=True, advance=True,
                         worker_anomalies_fn=lambda: ([], []), runaway_procs_fn=lambda: [])
        wm = sync.load_watermark(self.exp)
        self.assertEqual(wm["last_savant_sweep_utc"], LAST)
        self.assertEqual(wm["compactions_since_savant_sweep"], 1)
        self.assertEqual(wm["scan_count"], 1)

    def test_mark_reset(self):
        self.assertTrue(sync.pin_watermark(self.exp, {"compactions_since_savant_sweep": 11}))
        original = self.watermark.read_bytes()
        self.run_sync("--mark-savant-sweep", str(self.exp / "missing.md"), expected=2)
        self.assertEqual(self.watermark.read_bytes(), original)
        self.assertIn(f"savant_sweep: 0/10 (last={NOW})", self.run_sync("--mark-savant-sweep", str(self.receipt)))
        wm = sync.load_watermark(self.exp)
        self.assertEqual(wm["last_savant_sweep_sha256"], hashlib.sha256(self.receipt.read_bytes()).hexdigest())
        self.assertEqual(wm["last_savant_sweep_utc"], NOW)
        self.assertEqual(wm["compactions_since_savant_sweep"], 0)
        self.assertEqual(wm["board_seq"], 42)
        self.assertFalse((self.exp / sync.MANIFEST_RELPATH).exists())


if __name__ == "__main__":
    unittest.main()
