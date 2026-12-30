#!/usr/bin/env python3
"""I1 regression tests for post_compaction_reanchor.py (per-slot budgets + ledger tail).

Run: python3 -I -B test_reanchor_i1.py [-v]
     python3 -I -B test_reanchor_i1.py --live   (kill-gate metrics on the live crystal/ledger, JSON)
Stdlib-only, zero bare asserts (unittest methods only), no writes outside tempdirs.
"""
from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

PLUGIN = Path.home() / ".gemini" / "config" / "plugins" / "aletheia-research"
SCRIPT = PLUGIN / "scripts" / "post_compaction_reanchor.py"
LIVE_EXP = Path.home() / "Projects" / "expedition"
CAP = 2900


def _load():
    spec = importlib.util.spec_from_file_location("post_compaction_reanchor_i1", str(SCRIPT))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {SCRIPT}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R = _load()


def _mk_exp(root: Path, crystal: str, ledger: str | None = None) -> Path:
    exp = root / "exp"
    (exp / "cartography" / "crystals").mkdir(parents=True)
    (exp / "cartography" / "crystals" / "coordinator_crystal.md").write_text(crystal, encoding="utf-8")
    if ledger is not None:
        (exp / "cartography" / "PI_IDEAS_LEDGER.md").write_text(ledger, encoding="utf-8")
    return exp


def _slice(exp: Path, **kw) -> str:
    old = os.environ.get("ALETHEIA_EXPEDITION_DIR")
    os.environ["ALETHEIA_EXPEDITION_DIR"] = str(exp)
    try:
        return R._build_crystal_reanchor_slice({}, **kw)
    finally:
        if old is None:
            os.environ.pop("ALETHEIA_EXPEDITION_DIR", None)
        else:
            os.environ["ALETHEIA_EXPEDITION_DIR"] = old


def _section(out: str, key: str) -> str:
    """Text of `## Slot <key>` up to the next slot / ledger label."""
    lines = out.splitlines()
    buf: list[str] = []
    on = False
    for ln in lines:
        if ln.startswith("## Slot ") or ln == R._LEDGER_LABEL:
            on = ln.startswith(f"## Slot {key}")
        if on:
            buf.append(ln)
    return "\n".join(buf)


def _big_crystal(slot4_lines: int = 40, slot5_lines: int = 12) -> str:
    parts = ["# Crystal:`coordinator`", "## Slot 1 Verbatim Formulae"]
    parts += [f"- F{i}: $x_{{{i}}} = {i}^2 + {i}$ exact" for i in range(200)]
    parts.append("## Slot 2 Active Proofs")
    parts += [f"- proof row {i} " + "p" * 120 for i in range(120)]
    parts.append("## Slot 3 Seams")
    parts += [f"- seam row {i} " + "s" * 120 for i in range(40)]
    parts.append("## Slot 4 Living PI Threads")
    parts += [f"- S4ROW{i:03d} `LPI-{300 + i}` thread " + "t" * 80 for i in range(slot4_lines)]
    parts.append("## Slot 5 Next-Wake Queue")
    parts += [f"- S5ROW{i:03d} next action " + "n" * 70 for i in range(slot5_lines)]
    return "\n".join(parts) + "\n"


class SliceTests(unittest.TestCase):
    def test_small_crystal_all_slots_full(self):
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), "# C\n## Slot 1 F\n- $a=b$\n## Slot 2 P\n- skip\n## Slot 3 S\n- skip\n## Slot 4 T\n- LPI-01 alive\n## Slot 5 N\n- go\n")
            out = _slice(exp)
            for need in ("## Slot 1", "$a=b$", "## Slot 4", "LPI-01 alive", "## Slot 5", "- go"):
                self.assertIn(need, out)
            self.assertNotIn("## Slot 2", out)
            self.assertNotIn("## Slot 3", out)
            self.assertLessEqual(len(out.encode("utf-8")), CAP)

    def test_large_crystal_over_32k_budgets(self):
        text = _big_crystal()
        self.assertGreater(len(text.encode("utf-8")), 32 * 1024)
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), text)
            out = _slice(exp)
            n = len(out.encode("utf-8"))
            self.assertLessEqual(n, CAP)
            s4, s5 = _section(out, "4"), _section(out, "5")
            self.assertTrue(s4.startswith("## Slot 4 Living PI Threads"))
            self.assertTrue(s5.startswith("## Slot 5 Next-Wake Queue"))
            self.assertIn("S4ROW039", s4, "newest (tail) Slot 4 line must be kept")
            self.assertNotIn("S4ROW000", s4, "oldest Slot 4 line should be dropped when over budget")
            self.assertIn("S5ROW011", s5, "newest (tail) Slot 5 line must be kept")
            self.assertGreaterEqual(len(s4.encode("utf-8")), R._SLOT4_MIN_BYTES - 150)
            self.assertGreaterEqual(len(s5.encode("utf-8")), R._SLOT5_MIN_BYTES - 120)
            self.assertIn("F0:", _section(out, "1"))

    def test_slot5_shorter_than_budget_is_complete(self):
        text = _big_crystal(slot5_lines=2)
        with tempfile.TemporaryDirectory() as td:
            out = _slice(_mk_exp(Path(td), text))
            s5 = _section(out, "5")
            self.assertIn("S5ROW000", s5)
            self.assertIn("S5ROW001", s5)

    def test_missing_slot4_slot5_fallback(self):
        with tempfile.TemporaryDirectory() as td:
            text = "# C\n## Slot 1 F\n" + "".join(f"- $y_{i}={i}$ " + "q" * 60 + "\n" for i in range(100))
            out = _slice(_mk_exp(Path(td), text))
            self.assertNotIn("## Slot 4", out)
            self.assertNotIn("## Slot 5", out)
            self.assertIn("## Slot 1", out)
            n = len(out.encode("utf-8"))
            self.assertLessEqual(n, CAP)
            self.assertGreater(n, CAP - 200, "Slot 1 should absorb the unused Slot 4/5 budget")

    def test_missing_slot1_still_restores_4_and_5(self):
        with tempfile.TemporaryDirectory() as td:
            out = _slice(_mk_exp(Path(td), "# C\n## Slot 4 T\n- LPI-9 x\n## Slot 5 N\n- y\n"))
            self.assertIn("## Slot 4", out)
            self.assertIn("## Slot 5", out)

    def test_utf8_multibyte_truncation(self):
        for s in ("é" * 50, "€" * 50, "𝔽" * 50, "a€𝔽é" * 20):
            for cap in range(0, 80):
                clipped = R._utf8_clip(s, cap)
                raw = clipped.encode("utf-8")
                self.assertLessEqual(len(raw), max(cap, 0))
                self.assertEqual(raw.decode("utf-8"), clipped)
        with tempfile.TemporaryDirectory() as td:
            huge = "- " + "𝔽€é" * 600  # one 5.4 KB multibyte line, forces clipping inside Slot 4/5
            text = f"# C\n## Slot 1 F\n- $a=b$\n## Slot 4 T\n{huge}\n## Slot 5 N\n{huge}\n"
            out = _slice(_mk_exp(Path(td), text))
            raw = out.encode("utf-8")
            self.assertLessEqual(len(raw), CAP)
            self.assertEqual(raw.decode("utf-8", errors="strict"), out)
            self.assertNotIn("\ufffd", out)
            self.assertIn("\u2026", out)

    def test_display_math_block_not_left_open(self):
        body = "".join(f"- row {i} " + "r" * 40 + "\n" for i in range(30))
        block = "$$\n" + "".join(f"x_{i} + y_{i} = {i}\\\\\n" for i in range(200)) + "$$\n"
        with tempfile.TemporaryDirectory() as td:
            out = _slice(_mk_exp(Path(td), f"# C\n## Slot 1 F\n{body}{block}## Slot 4 T\n- t\n## Slot 5 N\n- n\n"))
            s1 = [ln.strip() for ln in _section(out, "1").splitlines()]
            self.assertEqual(s1.count("$$") % 2, 0, "Slot 1 must not end inside a $$ block")

    def test_ledger_tail_newest_rows(self):
        old_rows = "".join(f"| **`LPI-{i:02d}`** | old idea {i} " + "o" * 200 + " |\n" for i in range(1, 400))
        new_rows = (
            "## Dec-29 wave\n"
            "- **`LPI-417` older-new — `ALIVE`:** a\n"
            "### `LPI-418` heading form — `ACTIVE`\n"
            "- **`LPI-419` newest — `ALIVE`:** " + "ü" * 400 + "\n"
            "- **`LPI-419` duplicate older mention should be deduped\n"
        )
        ledger = "# Ledger\n" + old_rows + new_rows
        self.assertGreater(len(ledger.encode("utf-8")), R._LEDGER_TAIL_BYTES)
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), "# C\n## Slot 1 F\n- $a=b$\n## Slot 4 T\n- t\n## Slot 5 N\n- n\n", ledger)
            rows = R._ledger_tail_rows(exp / "cartography" / "PI_IDEAS_LEDGER.md")
            self.assertEqual(len(rows), 3)
            self.assertIn("LPI-419` duplicate", rows[0])
            self.assertIn("LPI-418", rows[1])
            self.assertIn("LPI-417", rows[2])
            for r in rows:
                self.assertLessEqual(len(r.encode("utf-8")), R._LEDGER_ROW_MAX_BYTES)
            out = _slice(exp)
            self.assertIn(R._LEDGER_LABEL, out)
            self.assertIn("LPI-419", out)
            self.assertNotIn("LPI-01`", out, "oldest head rows must not be surfaced")
            self.assertLessEqual(len(out.encode("utf-8")), CAP)

    def test_runaway_crystal_capped(self):
        text = _big_crystal() + "".join(f"- pad {i} " + "z" * 200 + "\n" for i in range(1500))
        self.assertGreater(len(text.encode("utf-8")), R._CRYSTAL_READ_CAP_BYTES)
        with tempfile.TemporaryDirectory() as td:
            out = _slice(_mk_exp(Path(td), text))
            self.assertLessEqual(len(out.encode("utf-8")), CAP)
            self.assertIn("## Slot 4", out)

    def test_small_max_bytes_never_exceeded(self):
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), _big_crystal(), "- **`LPI-1` x\n")
            for cap in (0, 50, 200, 700, 1500, 2900, 3072):
                out = _slice(exp, max_bytes=cap)
                self.assertLessEqual(len(out.encode("utf-8")), cap)

    def test_symlink_crystal_skipped_with_warning(self):
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), "# C\n## Slot 1 F\n- $a=b$\n")
            c = exp / "cartography" / "crystals" / "coordinator_crystal.md"
            real = Path(td) / "real.md"
            c.rename(real)
            c.symlink_to(real)
            self.assertEqual(_slice(exp), "")


class HookEndToEnd(unittest.TestCase):
    def test_hook_subprocess_injects_slots(self):
        with tempfile.TemporaryDirectory() as td:
            exp = _mk_exp(Path(td), _big_crystal(), "- **`LPI-500` newest\n")
            tpath = Path(td) / "t.jsonl"
            tpath.write_text(json.dumps({"type": "CHECKPOINT", "step_index": 3}) + "\n", encoding="utf-8")
            env = dict(os.environ, PLUGIN_DATA=str(Path(td) / "state"), ALETHEIA_EXPEDITION_DIR=str(exp))
            p = subprocess.run(
                [sys.executable, "-I", "-B", "./scripts/post_compaction_reanchor.py"],
                input=json.dumps({"conversationId": "i1", "transcriptPath": str(tpath)}),
                capture_output=True, text=True, cwd=str(PLUGIN), env=env, timeout=10,
            )
            self.assertEqual(p.returncode, 0, p.stderr)
            steps = json.loads(p.stdout)["injectSteps"]
            out = steps[1]["systemMessage"]["systemMessage"]
            for need in ("## Slot 4", "## Slot 5", "LPI-500"):
                self.assertIn(need, out)
            self.assertLessEqual(len(out.encode("utf-8")), CAP)

    def test_builtin_self_test(self):
        p = subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), "--self-test"], capture_output=True, text=True, timeout=20)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertTrue(json.loads(p.stdout)["passed"])


def live_metrics(runs: int = 20) -> dict:
    """Kill-gate metrics: run the hook exactly as hooks.json does, on the live crystal + ledger."""
    lat: list[float] = []
    out = ""
    with tempfile.TemporaryDirectory() as td:
        tpath = Path(td) / "t.jsonl"
        tpath.write_text(json.dumps({"type": "CHECKPOINT", "step_index": 1}) + "\n", encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if k != "ALETHEIA_EXPEDITION_DIR"}
        for i in range(runs):
            env["PLUGIN_DATA"] = str(Path(td) / f"state{i}")
            t0 = time.perf_counter()
            p = subprocess.run(
                ["python3", "-I", "-B", "./scripts/post_compaction_reanchor.py"],
                input=json.dumps({"conversationId": f"live-{i}", "transcriptPath": str(tpath), "workspacePaths": [str(LIVE_EXP)]}),
                capture_output=True, text=True, cwd=str(PLUGIN), env=env, timeout=10,
            )
            lat.append((time.perf_counter() - t0) * 1000.0)
            if p.returncode != 0:
                raise RuntimeError(f"hook rc={p.returncode}: {p.stderr}")
            out = json.loads(p.stdout)["injectSteps"][1]["systemMessage"]["systemMessage"]
    lat.sort()
    p95 = lat[max(0, int(round(0.95 * len(lat))) - 1)]
    return {
        "slot4_present": "## Slot 4" in out,
        "slot5_present": "## Slot 5" in out,
        "lpi_present": "LPI-" in out,
        "slice_bytes": len(out.encode("utf-8")),
        "runs": runs,
        "p50_ms": round(lat[len(lat) // 2], 2),
        "p95_ms": round(p95, 2),
        "max_ms": round(lat[-1], 2),
    }


if __name__ == "__main__":
    if "--live" in sys.argv:
        m = live_metrics()
        ok = m["slot4_present"] and m["slot5_present"] and m["lpi_present"] and m["slice_bytes"] <= CAP and m["p95_ms"] < 50.0
        m["kill_gate"] = "PASS" if ok else "FAIL"
        print(json.dumps(m, sort_keys=True))
        raise SystemExit(0 if ok else 1)
    unittest.main()
