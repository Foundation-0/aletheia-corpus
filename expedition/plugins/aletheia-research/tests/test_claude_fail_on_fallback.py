#!/usr/bin/env python3
"""Unit tests for default-on Claude fail-on-fallback guard (SOP-26)."""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


PLUGIN_ROOT = Path(__file__).resolve().parent.parent
RUNNER_PATH = PLUGIN_ROOT / "scripts" / "ext_worker_run.py"
HANDLERS_PATH = PLUGIN_ROOT / "mcp_server" / "handlers.py"
SELECTOR_PATH = PLUGIN_ROOT / "scripts" / "select_pareto_model.py"


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


ewr = _load_module("ext_worker_run_fof_test", RUNNER_PATH)


class TestClaudeFailOnFallback(unittest.TestCase):
    def _write_lines(self, tmp: Path, name: str, objs: list[dict]) -> Path:
        p = tmp / name
        with open(p, "w", encoding="utf-8") as fh:
            for o in objs:
                fh.write(json.dumps(o) + "\n")
        return p

    def test_pure_opus56_with_date_suffix_and_aux_haiku(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            log = self._write_lines(
                Path(td),
                "pure.log",
                [
                    {"type": "system", "subtype": "init", "model": "claude-opus-5-6"},
                    {"type": "assistant", "message": {"model": "claude-opus-5-6-20261201"}},
                    {"type": "assistant", "message": {"model": "claude-haiku-5-5"}},
                    {"type": "assistant", "message": {"model": "<synthetic>"}},
                    {
                        "type": "result",
                        "modelUsage": {
                            "claude-opus-5-6": {"inputTokens": 120, "outputTokens": 40},
                            "claude-haiku-5-5": {"inputTokens": 10, "outputTokens": 5},
                            "claude-opus-5-5": {"inputTokens": 0, "outputTokens": 0},
                        },
                    },
                ],
            )
            audit = ewr.audit_claude_stream_models(log, "claude-opus-5-6")
            self.assertFalse(audit["silent_fallback"])
            self.assertEqual(audit["fallback_models"], [])
            self.assertEqual(audit["primary_events"], 1)
            row = ewr.claude_models_row(audit)
            self.assertIsNotNone(row)
            self.assertIn("pure=claude-opus-5-6", row or "")

    def test_detects_refusal_fallback_before_assistant_turn(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            log = self._write_lines(
                Path(td),
                "refusal.log",
                [
                    {"type": "system", "subtype": "init", "model": "claude-opus-5-6"},
                    {
                        "type": "system",
                        "subtype": "model_refusal_fallback",
                        "trigger": "refusal",
                        "original_model": "claude-opus-5-6",
                        "fallback_model": "claude-opus-5-5",
                    },
                ],
            )
            audit = ewr.audit_claude_stream_models(log, "claude-opus-5-6")
            self.assertTrue(audit["silent_fallback"])
            self.assertEqual(audit["fallback_models"], ["claude-opus-5-5"])
            self.assertEqual(audit["first_fallback_line"], 2)
            row = ewr.claude_models_row(audit)
            self.assertIsNotNone(row)
            self.assertIn("SILENT_FALLBACK_DETECTED", row or "")
            self.assertIn("claude-opus-5-5", row or "")
            self.assertIn("aborted_pre_assistant", row or "")

    def test_detects_assistant_switch_init_mismatch_and_model_usage(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            log_ast = self._write_lines(
                base,
                "ast.log",
                [
                    {"type": "system", "subtype": "init", "model": "claude-opus-5-6"},
                    {"type": "assistant", "message": {"model": "claude-opus-5-5"}},
                ],
            )
            a1 = ewr.audit_claude_stream_models(log_ast, "claude-opus-5-6")
            self.assertTrue(a1["silent_fallback"])
            self.assertEqual(a1["fallback_models"], ["claude-opus-5-5"])

            log_init = self._write_lines(
                base,
                "init.log",
                [{"type": "system", "subtype": "init", "model": "claude-opus-5-5"}],
            )
            a2 = ewr.audit_claude_stream_models(log_init, "claude-opus-5-6")
            self.assertTrue(a2["silent_fallback"])
            self.assertEqual(a2["fallback_models"], ["claude-opus-5-5"])

            log_usage = self._write_lines(
                base,
                "usage.log",
                [
                    {"type": "system", "subtype": "init", "model": "claude-opus-5-6"},
                    {"type": "assistant", "message": {"model": "claude-opus-5-6"}},
                    {
                        "type": "result",
                        "modelUsage": {
                            "claude-opus-5-6": {"inputTokens": 100, "outputTokens": 20},
                            "claude-opus-5-5": {"inputTokens": 50, "outputTokens": 10},
                        },
                    },
                ],
            )
            a3 = ewr.audit_claude_stream_models(log_usage, "claude-opus-5-6")
            self.assertTrue(a3["silent_fallback"])
            self.assertEqual(a3["fallback_models"], ["claude-opus-5-5"])

    def test_mid_stream_abort_triggers_on_refusal_and_model_usage(self) -> None:
        cases = [
            json.dumps(
                {
                    "type": "system",
                    "subtype": "model_refusal_fallback",
                    "original_model": "claude-opus-5-6",
                    "fallback_model": "claude-opus-5-5",
                }
            ),
            json.dumps(
                {
                    "type": "assistant",
                    "message": {"model": "claude-opus-5-5"},
                }
            ),
            json.dumps(
                {
                    "type": "result",
                    "modelUsage": {"claude-opus-5-5": {"inputTokens": 12, "outputTokens": 3}},
                }
            ),
        ]
        for idx, line in enumerate(cases):
            with tempfile.TemporaryDirectory() as td:
                log_path = Path(td) / f"live_{idx}.log"
                fd = os.open(log_path, os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o600)
                script = (
                    "import sys, time\n"
                    f"sys.stdout.write({line!r} + '\\n')\n"
                    "sys.stdout.flush()\n"
                    "time.sleep(30)\n"
                )
                proc = subprocess.Popen(
                    [sys.executable, "-I", "-B", "-c", script],
                    stdout=fd,
                    stderr=subprocess.STDOUT,
                    start_new_session=True,
                )
                try:
                    rc, aborted = ewr._wait_claude_with_fallback_abort(proc, fd, "claude-opus-5-6", 10.0)
                    self.assertEqual(rc, 4)
                    self.assertTrue(aborted)
                finally:
                    proc.kill()
                    proc.wait(timeout=5)
                    os.close(fd)

    def test_default_on_fail_on_fallback_and_opt_out(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            fake_bin = base / "bin"
            fake_bin.mkdir()
            fake_claude = fake_bin / "claude"
            fake_claude.write_text(
                "#!/usr/bin/env python3\n"
                "import json, sys\n"
                "print(json.dumps({'type':'system','subtype':'init','model':'claude-opus-5-6'}), flush=True)\n"
                "print(json.dumps({'type':'system','subtype':'model_refusal_fallback','original_model':'claude-opus-5-6','fallback_model':'claude-opus-5-5'}), flush=True)\n"
                "print(json.dumps({'type':'assistant','message':{'model':'claude-opus-5-5','content':[{'type':'text','text':'hi'}]}}), flush=True)\n",
                encoding="utf-8",
            )
            fake_claude.chmod(0o755)
            prompt = base / "prompt.md"
            prompt.write_text("Prove that 2 + 2 = 4 in pure arithmetic.\n", encoding="utf-8")
            tel = base / "atif.jsonl"
            env = os.environ.copy()
            env["PATH"] = f"{fake_bin}:{env.get('PATH', '')}"
            env["ALETHEIA_ATIF_TELEMETRY"] = str(tel)
            env["PYTHONDONTWRITEBYTECODE"] = "1"

            # 1) Default (NO --fail-on-fallback flag passed): MUST abort with rc=4 and record fallback_models
            log1 = base / "run1.log"
            cp1 = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(RUNNER_PATH),
                    "--cli",
                    "claude",
                    "--model",
                    "claude-opus-5-6",
                    "--scope",
                    "pure-lean",
                    "--prompt",
                    str(prompt),
                    "--log",
                    str(log1),
                    "--cwd",
                    str(base),
                    "--pool-lock-dir",
                    str(base / "locks1"),
                ],
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(cp1.returncode, 4, msg=cp1.stdout + cp1.stderr)
            self.assertIn("ABORTED_MID_STREAM rc=4", cp1.stdout)
            self.assertIn("SILENT_FALLBACK_DETECTED", cp1.stdout)
            self.assertIn("claude-opus-5-5", cp1.stdout)

            # 2) Explicit --allow-fallback: completes rc=0, still reports SILENT_FALLBACK_DETECTED
            log2 = base / "run2.log"
            cp2 = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(RUNNER_PATH),
                    "--cli",
                    "claude",
                    "--model",
                    "claude-opus-5-6",
                    "--scope",
                    "pure-lean",
                    "--allow-fallback",
                    "--prompt",
                    str(prompt),
                    "--log",
                    str(log2),
                    "--cwd",
                    str(base),
                    "--pool-lock-dir",
                    str(base / "locks2"),
                ],
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(cp2.returncode, 0, msg=cp2.stdout + cp2.stderr)
            self.assertIn("SILENT_FALLBACK_DETECTED", cp2.stdout)

            recs = [json.loads(ln) for ln in tel.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(recs), 2)
            self.assertEqual(recs[0]["rc"], 4)
            self.assertEqual(recs[0]["model"], "claude-opus-5-6->claude-opus-5-5")
            self.assertEqual(recs[1]["rc"], 0)
            self.assertEqual(recs[1]["model"], "claude-opus-5-6->claude-opus-5-5")

    def test_defense_in_depth_callers_pass_fail_on_fallback(self) -> None:
        h_text = HANDLERS_PATH.read_text(encoding="utf-8")
        self.assertIn('if fam == "claude":', h_text)
        self.assertIn('"--fail-on-fallback"', h_text)
        s_text = SELECTOR_PATH.read_text(encoding="utf-8")
        self.assertIn(
            '"claude": "ext_worker_run.py --cli claude --read-only --thinking low --fail-on-fallback"',
            s_text,
        )


if __name__ == "__main__":
    unittest.main()
