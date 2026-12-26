#!/usr/bin/env python3
"""Run telemetry: figures per CLI log format, fail-open writes, roll-up arithmetic, and the selector selftest (R4-safe)."""
from __future__ import annotations

from contextlib import closing, redirect_stderr, redirect_stdout
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import sqlite3
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import ext_worker_run as ewr
import host_resource_guard as hrg
import select_pareto_model as spm

FIELDS = ["ts_utc", "cli", "model", "rc", "elapsed_s", "expect_present", "input_tokens", "cached_tokens", "output_tokens", "steps",
          "ctx_cliff_risk", "scope"]


def equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


def lines(*events: dict) -> str:
    return "".join(json.dumps(e) + "\n" for e in events)


def claude_call(mid: str, new: int, cached: int, model: str = "claude-opus-5-6", **extra) -> dict:
    usage = {"input_tokens": 2, "cache_creation_input_tokens": new, "cache_read_input_tokens": cached, "output_tokens": 5}
    return {"type": "assistant", "message": {"id": mid, "model": model, "usage": usage}, **extra}


CLAUDE_RESULT = {"type": "result", "num_turns": 2, "usage": {"input_tokens": 4, "cache_creation_input_tokens": 996, "cache_read_input_tokens": 9000, "output_tokens": 70}}


class TempCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="atif_")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ledger = self.root / "cache" / "atif.jsonl"
        env = patch.dict(os.environ, {ewr.TELEMETRY_ENV: str(self.ledger), "HERMES_HOME": str(self.root / "hermes")})
        env.start()
        self.addCleanup(env.stop)


class ExtractionTests(TempCase):
    def figures(self, cli: str, text: str) -> tuple:
        log = self.root / "worker.log"
        log.write_text(text, encoding="utf-8")
        got = ewr.extract_atif_telemetry(cli, str(log))
        return got["input_tokens"], got["cached_tokens"], got["output_tokens"], got["steps"], got["ctx_cliff_risk"]

    def test_each_log_format(self) -> None:
        opencode = {"type": "step_finish", "part": {"tokens": {"input": 200, "output": 30, "reasoning": 12, "cache": {"read": 800, "write": 0}}}}
        request = {"type": "event", "event": {"type": "model_request_end", "usage": {"inputTokens": 500, "outputTokens": 9, "cacheReadTokens": 400}}}
        muse = {"payload": {"kind": "run_usage", "completed_calls": 1, "models": [{"input_tokens": 5, "cached_tokens": 1, "output_tokens": 1}]}}
        muse_last = {"payload": {"kind": "run_usage", "completed_calls": 3, "models": [
            {"input_tokens": 900, "cached_tokens": 600, "output_tokens": 40}, {"input_tokens": 100, "cached_tokens": 0, "output_tokens": 2}]}}
        vibe = "notice: keyring\n" + json.dumps([{"role": "user"}, {"role": "assistant"}, {"toolCallId": "t1", "role": None}], indent=2) + "\n"
        codex = [{"type": "item.completed", "item": {}}] * 3 + [{"type": "turn.completed", "usage": {"input_tokens": 1000, "cached_input_tokens": 700, "output_tokens": 50}}]
        qwen = [{"type": "assistant", "message": {"id": "a", "model": "qwen4-max", "usage": {"input_tokens": 0, "output_tokens": 0}}},
                {"type": "assistant", "message": {"id": "b", "model": "qwen4-max", "usage": {"input_tokens": 80, "cache_read_input_tokens": 60, "output_tokens": 7}}}]
        for cli, text, expected in (
            # The same message id repeats per content block, and sub-agent messages are not the main context.
            ("claude", lines(claude_call("m1", 498, 4000), claude_call("m1", 498, 4000), claude_call("s", 400_000, 0, parent_tool_use_id="t"),
                             claude_call("m2", 498, 5000), CLAUDE_RESULT), (10_000, 9000, 70, 2, False)),
            ("claude", lines(claude_call("m1", 498, 4000), claude_call("m1", 498, 4000)), (4500, 4000, None, 1, False)),  # Killed: no result.
            ("claude", lines(CLAUDE_RESULT, CLAUDE_RESULT), (20_000, 18_000, 140, 4, False)),
            ("qwen", lines(*qwen), (80, 60, 7, 1, False)),
            ("codex", "warning\n" + lines(*codex), (1000, 700, 50, 3, False)),
            ("opencode", lines(opencode, opencode), (2000, 1600, 84, 2, False)),
            ("commandcode", lines(request, request), (1000, 800, 18, 2, False)),
            ("commandcode", lines(request, {"type": "result", "usage": {"inputTokens": 510, "outputTokens": 9, "cacheReadTokens": 400}}), (510, 400, 9, 1, False)),
            ("muse", lines(muse, muse_last), (1000, 600, 42, 3, False)),
            ("vibe", vibe, (None, None, None, 2, None)),
            ("vibe", "crashed before any output\n", (None, None, None, None, None)),
            ("hermes", '{"type":"result"}\nplain text\n', (None, None, None, None, None)),
            ("codex", "", (None, None, None, None, None)),
        ):
            with self.subTest(cli=cli, text=text[:60]):
                equal(self.figures(cli, text), expected)

    def test_hermes_figures_come_from_its_session_database(self) -> None:
        home = self.root / "hermes"
        home.mkdir()
        equal(self.figures("hermes", "done\n\nsession_id: s1\n"), (None,) * 5)  # No database.
        with closing(sqlite3.connect(home / "state.db")) as conn:
            conn.execute("CREATE TABLE sessions (id TEXT, input_tokens INTEGER, cache_read_tokens INTEGER, cache_write_tokens INTEGER, "
                         "output_tokens INTEGER, api_call_count INTEGER)")
            conn.executemany("INSERT INTO sessions VALUES (?, ?, ?, ?, ?, ?)",
                             [("s1", 100, 900, 0, 40, 3), ("s2", 100, 299_900, 0, 7, 9), ("s3", 0, 0, 0, 0, 0)])
            conn.commit()
        before = (home / "state.db").read_bytes()
        for text, expected in (
            ("quoted\nsession_id: s2\nanswer\n\nsession_id: s1\n", (1000, 900, 40, 3, False)),  # The last ID is Hermes' own.
            ("x\nsession_id: s2\n", (300_000, 299_900, 7, 9, None)),  # Only a run total is known.
            ("x\nsession_id: s3\n", (None,) * 5),  # Never reached the model.
            ("x\nsession_id: unknown\n", (None,) * 5),
            ("x\nsession_id: s1' OR '1'='1\n", (None,) * 5),
            ("killed before the ID\n", (None,) * 5),
        ):
            with self.subTest(text=text):
                equal(self.figures("hermes", text), expected)
        equal((home / "state.db").read_bytes(), before)

    def test_context_cliff_is_about_one_request(self) -> None:
        many = [claude_call(f"m{n}", 98, 99_900) for n in range(10)]  # A million tokens in total, 100k at a time.
        equal(self.figures("claude", lines(*many))[4], False)
        equal(self.figures("claude", lines(claude_call("m", 0, 299_997)))[4], False)
        equal(self.figures("claude", lines(claude_call("m", 0, 299_998)))[4], True)  # Exactly 300,000 with the 2 uncached.
        total = {"type": "turn.completed", "usage": {"input_tokens": 300_000, "cached_input_tokens": 0, "output_tokens": 1}}
        equal(self.figures("codex", lines(total))[4], None)  # Only a run total is known, so neither answer is safe.

    def test_hostile_values_are_not_counted(self) -> None:
        for bad in (True, -5, "7", 1.5, None, [1], {"a": 1}):
            usage = {"input_tokens": bad, "cached_input_tokens": bad, "output_tokens": 3}
            equal(self.figures("codex", lines({"type": "turn.completed", "usage": usage})), (None, None, 3, None, None))
        for text in ('{"type":"turn.completed","usage":[1]}\n', "{" * 5000 + "\n", '{"type":"turn.completed"\n', "[1,2]\n"):
            equal(self.figures("codex", text)[:3], (None, None, None))


class LauncherTests(TempCase):
    def launch(self, worker: str, *extra: str, cli: str = "codex", model: str = "gpt-6.3-astra", wait_timeout: bool = False) -> tuple[int, str]:
        prompt = self.root / "prompt.txt"
        prompt.write_text("Tidy the panel layout.\n", encoding="utf-8")
        args = ["--cli", cli, "--model", model, "--prompt", str(prompt), "--log", str(self.root / "w.log"), "--pool-lock-dir", str(self.root),
                "--cwd", str(self.root), "--timeout", "60", *extra]
        snap = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
        real_wait, out = subprocess.Popen.wait, io.StringIO()

        def short_wait(proc, timeout=None):
            return real_wait(proc, 0.3 if wait_timeout and timeout == 120 else timeout)

        with patch.object(hrg, "read_ext_cli_snapshot", return_value=snap), patch.object(ewr, "homing_summary", return_value=None), \
             patch.object(ewr, "build_argv", return_value=[sys.executable, "-I", "-B", "-c", worker]), \
             patch.object(subprocess.Popen, "wait", new=short_wait), redirect_stdout(out):
            return ewr.main(args), out.getvalue()

    def records(self) -> list[dict]:
        return [json.loads(row) for row in self.ledger.read_text(encoding="utf-8").splitlines()]

    def test_one_record_per_run_with_the_final_exit_code(self) -> None:
        usage = lines({"type": "turn.completed", "usage": {"input_tokens": 100, "cached_input_tokens": 40, "output_tokens": 5}})
        made, old = self.root / "made.txt", self.root / "old.txt"
        old.write_text("from an earlier run", encoding="utf-8")
        write = f"open({str(made)!r}, 'w').write('x')\nprint({usage!r}, end='')"
        cases = (
            (write, ("--scope", "systems", "--expect", str(made)), False, (0, True, 100, "systems")),
            (write, (), False, (0, None, 100, "")),
            ("pass", ("--expect", str(self.root / "never")), False, (4, False, None, "")),
            ("pass", ("--expect", str(old)), False, (0, False, None, "")),  # Present, but not made by this run.
            ("pass", ("--receipt", str(old)), False, (0, False, None, "")),
            ("raise SystemExit(7)", (), False, (7, None, None, "")),
            ("import time; time.sleep(60)", (), True, (124, None, None, "")),
        )
        for number, (worker, extra, late, expected) in enumerate(cases, 1):
            with self.subTest(case=number):
                rc, _ = self.launch(worker, *extra, wait_timeout=late)
                rows = self.records()
                equal(len(rows), number)
                equal((rows[-1]["rc"], rows[-1]["expect_present"], rows[-1]["input_tokens"], rows[-1]["scope"]), expected)
                equal(rc, rows[-1]["rc"])
                equal(list(rows[-1]), FIELDS)
        equal(stat.S_IMODE(self.ledger.stat().st_mode), 0o600)
        text = self.ledger.read_text(encoding="utf-8")
        if "Tidy" in text or str(self.root) in text:
            raise AssertionError("telemetry holds prompt text or paths")

    def test_no_record_when_nothing_ran(self) -> None:
        equal(self.launch("pass", "--dry-run")[0], 0)
        equal(self.launch("pass", model="gpt-6-luna")[0], 2)
        equal(self.ledger.exists(), False)

    def test_another_model_is_not_credited_to_the_requested_one(self) -> None:
        for cli, asked, answered, expected in (
            ("claude", "claude-opus-5-6", "claude-opus-5-6-20261201", "claude-opus-5-6"),
            ("claude", "claude-opus-5-6", "claude-opus-5-5", "claude-opus-5-6->claude-opus-5-5"),
            ("qwen", "qwen4-max", "qwen4-max", "qwen4-max"), ("qwen", "qwen4-max", "glm-5.3", "qwen4-max->glm-5.3"),
        ):
            self.launch(f"print({lines(claude_call('m', 1, 1, answered))!r}, end='')", "--scope", "ui", cli=cli, model=asked)
            equal(self.records()[-1]["model"], expected)

    def test_planted_telemetry_faults_never_reach_the_caller(self) -> None:
        rc, good = self.launch("raise SystemExit(3)")
        target = self.root / "target"
        fifo, link, folder = self.root / "fifo", self.root / "link", self.root / "folder"
        os.mkfifo(fifo)
        link.symlink_to(target)
        folder.mkdir()
        for path in (fifo, link, folder, self.root / "prompt.txt" / "x.jsonl", Path("/proc/nope/x"), Path("/dev/full")):
            with patch.dict(os.environ, {ewr.TELEMETRY_ENV: str(path)}):
                got, out = self.launch("raise SystemExit(3)")
            equal((got, len(out.splitlines())), (rc, len(good.splitlines())))
        equal(target.exists(), False)
        for name in ("append_telemetry", "extract_atif_telemetry"):
            with patch.object(ewr, name, side_effect=RuntimeError("planted")):
                equal(self.launch("raise SystemExit(3)")[0], 3)
        rows = self.records()
        equal(len(rows), 2)  # The first run, and the one whose log could not be read: its outcome is kept.
        equal((rows[-1]["rc"], rows[-1]["input_tokens"], list(rows[-1])), (3, None, FIELDS))

    def test_concurrent_appends_stay_whole(self) -> None:
        code = (f"import sys; sys.path.insert(0, {str(SCRIPTS)!r})\nimport ext_worker_run as e\n"
                "for n in range(200): e.append_telemetry({'who': sys.argv[1], 'n': n, 'pad': 'x' * 300})\n")
        procs = [subprocess.Popen([sys.executable, "-I", "-B", "-c", code, str(k)]) for k in range(4)]
        equal([p.wait(timeout=60) for p in procs], [0] * 4)
        rows = self.records()
        equal(len({(r["who"], r["n"]) for r in rows}), 800)


class RollupTests(TempCase):
    NOW = datetime(2026, 12, 24, 12, tzinfo=timezone.utc).timestamp()

    @staticmethod
    def row(**kw) -> dict:
        return {"ts_utc": "2026-12-24T10:00:00Z", "cli": "codex", "model": "m", "rc": 0, "elapsed_s": 10.0, "expect_present": None, "input_tokens": 100,
                "cached_tokens": 50, "output_tokens": 1, "steps": 1, "ctx_cliff_risk": False, "scope": "", **kw}

    def test_rates_medians_and_cache_ratio(self) -> None:
        rows = [self.row(), self.row(elapsed_s=20.4, input_tokens=300, cached_tokens=0), self.row(rc=124, elapsed_s=61.0, input_tokens=None, ctx_cliff_risk=None),
                self.row(expect_present=False, elapsed_s=30, ctx_cliff_risk=True),
                self.row(cli="vibe", input_tokens=None, cached_tokens=None), self.row(ts_utc="2026-11-20T00:00:00Z", rc=1)]
        torn = ['{"ts_utc": "2026-12', "[]", '{"cli":"x"}', json.dumps(self.row(rc=True)), json.dumps(self.row(elapsed_s=-1)), json.dumps(self.row(ts_utc="soon")),
                json.dumps(self.row()).replace("10.0", "1e999"), json.dumps(self.row()).replace("10.0", "NaN")]
        self.ledger.parent.mkdir()
        self.ledger.write_bytes((lines(*rows) + "\n".join(torn) + "\n").encode() + b"\xff\xfe\n")
        res = spm.rollup_atif(str(self.ledger), 30, self.NOW)
        equal((res["runs"], res["skipped_lines"]), (5, 9))
        equal(res["models"], [
            {"cli": "codex", "model": "m", "runs": 4, "ok": 2, "ok_pct": 50, "timeouts": 1, "med_wall_s": 25, "cache_pct": 20, "ctx_cliff": 1, "few": True},
            {"cli": "vibe", "model": "m", "runs": 1, "ok": 1, "ok_pct": 100, "timeouts": 0, "med_wall_s": 10, "cache_pct": None, "ctx_cliff": 0, "few": True}])
        equal(spm.rollup_atif(str(self.ledger), 365, self.NOW)["models"][0]["runs"], 5)
        with patch.object(spm, "MAX_ATIF_BYTES", len(lines(rows[-1])) + 5 + sum(len(t) + 1 for t in torn) + 3):
            equal(spm.rollup_atif(str(self.ledger), 365, self.NOW)["runs"], 1)  # Only whole lines of the newest part.

    def test_command_reads_the_ledger_and_leaves_the_db_alone(self) -> None:
        def run(*args: str) -> tuple[int, str]:
            out = io.StringIO()
            with redirect_stdout(out), redirect_stderr(out):
                rc = spm.main(list(args))
            return rc, out.getvalue()

        before = hashlib.sha256(Path(spm.DEFAULT_DB_PATH).read_bytes()).hexdigest()
        equal(run("--rollup-atif"), (0, "[atif-rollup] window=30d runs=0 models=0 skipped_lines=0\n"))  # No ledger yet.
        ewr.append_telemetry(self.row(ts_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")))
        equal(json.loads(run("--rollup-atif", "--json")[1])["models"][0]["ok"], 1)
        rc, text = run(f"--rollup-atif={self.ledger}", "--window-days", "7")
        equal((rc, text.splitlines()[1]), (0, "  codex m: ok=1/1 (100%, few) median=10s cache=50% timeouts=0 ctx_cliff=0"))
        for bad in ("0", "366", "x"):
            equal(run("--rollup-atif", "--window-days", bad)[0], 2)
        equal(hashlib.sha256(Path(spm.DEFAULT_DB_PATH).read_bytes()).hexdigest(), before)


class SelectorSelftestTests(TempCase):
    def damaged(self, change) -> tuple[int, dict]:
        db = json.loads(Path(spm.DEFAULT_DB_PATH).read_text(encoding="utf-8"))
        change(db)
        path = self.root / "db.json"
        path.write_text(json.dumps(db), encoding="utf-8")
        return spm.run_selftest(path)

    def test_all_controls_pass_and_ignore_provider_status(self) -> None:
        rc, report = spm.run_selftest()
        equal((rc, report["passed"], report["total"], report["live_db"]["passed"], report["live_db"]["total"]), (0, 28, 28, 7, 7))

        def outage(db: dict) -> None:
            for m in db["models"]:
                if m["cli"] == "opencode":
                    m["status"] = "exhausted"

        equal(self.damaged(outage)[0], 0)

    def test_planted_live_db_faults_are_caught(self) -> None:
        def claude_allowed(db: dict) -> None:
            next(m for m in db["models"] if m["cli"] == "claude")["h4_rl_allowed"] = True

        def disguised(db: dict) -> None:
            db["models"].append({**next(m for m in db["models"] if m["cli"] == "codex"), "id": "x/y", "model_arg": "gpt-6-luna", "status": "active"})

        for change in (claude_allowed, disguised, lambda db: db["models"].append(db["models"][0])):
            with self.assertRaises(spm.ParetoError):
                self.damaged(change)

        def one_cli_left(db: dict) -> None:
            for m in db["models"]:
                m["status"] = "active" if m["cli"] == "muse" else "exhausted"

        rc, report = self.damaged(one_cli_left)
        equal((rc, report["verdict"], report["passed"]), (1, "FAIL", 28))
        if "L05_every_task_has_two_peers" not in [c["id"] for c in report["live_db"]["checks"] if not c["pass"]]:
            raise AssertionError(report["live_db"])
        with patch.object(spm, "check_banned_entry", return_value=None):
            equal(spm.run_selftest()[0], 1)  # A disabled guard still fails the controls.

    def test_an_edited_fixture_is_refused(self) -> None:
        copy = self.root / "fixture.json"
        copy.write_bytes(Path(spm.FIXTURE_PATH).read_bytes().replace(b'"status":"exhausted"', b'"status":"active"   ', 1))
        with patch.object(spm, "FIXTURE_PATH", str(copy)), self.assertRaisesRegex(spm.ParetoError, "FIXTURE_SHA256"):
            spm.run_selftest()


if __name__ == "__main__":
    unittest.main()
