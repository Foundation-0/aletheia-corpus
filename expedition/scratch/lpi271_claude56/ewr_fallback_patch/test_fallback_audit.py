#!/usr/bin/env python3
"""Silent-fallback audit controls for ext_worker_run.py (stdlib only, R4-safe, no network, no real CLI).

    python3 -I -B test_fallback_audit.py

Output has no times or paths, so all three R4 modes must print identical bytes.
End-to-end cases run the real main() against a fake `claude` executable on PATH.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
TARGET = next((p for p in (HERE / "ext_worker_run.py", HERE.parent / "scripts" / "ext_worker_run.py") if p.is_file()), None)
if TARGET is None:
    raise SystemExit("ext_worker_run.py not found next to this test or in ../scripts")
LIVE = Path.home() / ".gemini" / "config" / "plugins" / "aletheia-research"
for extra in ("scripts", "hooks"):  # Unpatched sibling modules, read-only.
    sys.path.append(str(LIVE / extra))
spec = importlib.util.spec_from_file_location("ext_worker_run", TARGET)
ewr = importlib.util.module_from_spec(spec)
sys.modules["ext_worker_run"] = ewr
spec.loader.exec_module(ewr)

O56, O55, O5 = "claude-opus-5-6", "claude-opus-5-5", "claude-opus-5"
S56, S55, HAIKU = "claude-sonnet-5-6", "claude-sonnet-5-5", "claude-haiku-5-5"
SNAP = dict(mem_avail_gib=19.0, nproc=16, load1=1.0, psi_mem_some10=0.0, heavy_lock_held=False)
TESTS = []


def test(fn):
    TESTS.append(fn)
    return fn


def eq(actual, expected, what="value") -> None:
    if actual != expected:
        raise AssertionError(f"{what}: expected {expected!r}, got {actual!r}")


def has(text: str, needle: str) -> None:
    if needle not in text:
        raise AssertionError(f"missing {needle!r} in {text!r}")


def init(model=O56) -> str:
    return json.dumps({"type": "system", "subtype": "init", "model": model})


def msg(model, text="ok") -> str:
    return json.dumps({"type": "assistant", "message": {"model": model, "content": [{"type": "text", "text": text}]}})


RESULT = json.dumps({"type": "result", "subtype": "success", "result": "FINAL ANSWER"})


def audit(root: Path, lines, requested=O56) -> dict:
    log = root / "a.jsonl"
    log.write_bytes(b"".join((x if isinstance(x, bytes) else x.encode()) + b"\n" for x in lines))
    return ewr.audit_claude_stream_models(log, requested)


def run_main(root: Path, lines, *flags, model=O56, worker_rc=0, cli="claude") -> tuple[int, str]:
    fixture = root / "fixture.jsonl"
    fixture.write_text("\n".join(lines) + "\n", encoding="utf-8")
    bindir = root / "bin"
    bindir.mkdir(exist_ok=True)
    fake = bindir / cli
    fake.write_text(f'#!/bin/sh\ncat "$EWR_FIXTURE"\nexit {worker_rc}\n', encoding="utf-8")
    fake.chmod(0o755)
    prompt = root / "prompt.md"
    prompt.write_text("Say hello.\n", encoding="utf-8")
    args = ["--cli", cli, "--model", model, "--prompt", str(prompt), "--log", str(root / "run.jsonl"),
            "--cwd", str(root), "--pool-lock-dir", str(root), "--timeout", "60", "--scope", "systems", *flags]
    out = io.StringIO()
    env = {"PATH": f"{bindir}{os.pathsep}{os.environ.get('PATH', '/usr/bin:/bin')}", "EWR_FIXTURE": str(fixture)}
    # homing_summary is an unrelated advisory that reads files outside this patch's scope.
    with patch.dict(os.environ, env), patch.object(ewr.hrg, "read_ext_cli_snapshot", return_value=SNAP), \
         patch.object(ewr, "homing_summary", return_value=None), redirect_stdout(out):
        rc = ewr.main(args)
    return rc, out.getvalue()


def model_rows(out: str) -> list[str]:
    return [ln for ln in out.splitlines() if ln.startswith("claude_models:")]


@test
def pure_opus56(root):
    a = audit(root, [init(), msg(O56), msg(O56), RESULT])
    eq(a["silent_fallback"], False)
    eq(a["models_seen"], {O56: 2})
    eq(a["seq"], [[2, O56]])
    eq((a["first_fallback_line"], a["fallback_models"]), (None, []))
    eq(ewr.claude_models_row(a), "claude_models: pure=claude-opus-5-6 counts=opus-5-6:2")


@test
def pure_opus56_with_haiku_subagent(root):
    a = audit(root, [init(), msg(O56), msg(HAIKU), msg(O56)])
    eq(a["silent_fallback"], False)
    eq(a["models_seen"], {O56: 2, HAIKU: 1})
    eq(a["seq"], [[2, O56], [3, HAIKU], [4, O56]])


@test
def turn1_fallback_to_opus5(root):
    a = audit(root, [init(), msg(O5), RESULT])
    eq((a["silent_fallback"], a["first_fallback_line"], a["fallback_models"]), (True, 2, [O5]))


@test
def turn1_fallback_to_opus55(root):
    a = audit(root, [init(), msg(O55), msg(O55)])
    eq((a["silent_fallback"], a["first_fallback_line"], a["fallback_models"]), (True, 2, [O55]))


@test
def every_listed_fallback_model_is_flagged(root):
    for requested, served in ((O56, "claude-opus-4-8"), (S56, S55), (S56, "claude-sonnet-5"), (O5, O55), (O5, O56)):
        eq(audit(root, [msg(served)], requested)["fallback_models"], [served], requested)


@test
def midturn_sticky_switchover(root):
    a = audit(root, [init(), msg(O56), "", msg(O56), msg(HAIKU), msg(O55), msg(O55), RESULT])
    eq((a["silent_fallback"], a["first_fallback_line"], a["fallback_models"]), (True, 6, [O55]))
    eq(a["seq"], [[2, O56], [5, HAIKU], [6, O55]])
    row = ewr.claude_models_row(a)
    eq(row, "claude_models: SILENT_FALLBACK_DETECTED requested=claude-opus-5-6 served=claude-opus-5-5 "
            "first_line=6 counts=opus-5-6:2,haiku-5-5:1,opus-5-5:2")


@test
def dated_snapshot_is_not_fallback(root):
    dated = O56 + "-20261201"
    for requested, served in ((O56, dated), (O56, O56 + "-2026-12-01"), (dated, O56), (dated, dated), ("Claude-Opus-5-6", O56.upper())):
        eq(audit(root, [msg(served)], requested)["silent_fallback"], False, f"{requested} vs {served}")
    for requested, served in ((O5, O55), (O56, O55 + "-20261201"), (O56, O56 + "-fast"), (dated, O56 + "-20261101"),
                              (O56, O56 + "0"), (O5, O56 + "-20261201")):
        eq(audit(root, [msg(served)], requested)["silent_fallback"], True, f"{requested} vs {served}")


@test
def malformed_lines_are_survived_and_counted(root):
    bad = ['[claude-code:unrecognized_model] {"model":"claude-opus-5-5"}', '{"type":"assistant","message":{"model":"claude-op',
           b"\xff\xfe\x00", "[" * 200_000]
    odd = ["[]", "null", "7", '"x"', "{}", '{"message":null}', '{"message":"claude-opus-5-5"}', '{"message":{"model":null}}',
           '{"message":{"model":5}}', '{"message":{"model":" "}}']
    a = audit(root, [*bad, *odd, msg(O56)])
    eq((a["silent_fallback"], a["models_seen"], a["skipped_lines"]), (False, {O56: 1}, len(bad)))
    a = audit(root, [*bad, *odd, msg(O55)])
    eq(a["first_fallback_line"], len(bad) + len(odd) + 1)


@test
def oversize_line_is_skipped_without_shifting_line_numbers(root):
    with patch.object(ewr, "MAX_STREAM_LINE", 300):
        a = audit(root, [msg(O56), msg(O56, "x" * 5000), msg(O55)])
    eq((a["models_seen"], a["first_fallback_line"], a["skipped_lines"]), ({O56: 1, O55: 1}, 3, 1))


@test
def quoted_model_text_is_not_a_served_model(root):
    a = audit(root, [msg(O56, msg(O55)), json.dumps({"type": "user", "message": {"role": "user", "content": msg(O55)}})])
    eq((a["silent_fallback"], a["models_seen"]), (False, {O56: 1}))


@test
def requested_haiku_is_checked(root):
    eq(audit(root, [msg(HAIKU)], HAIKU)["silent_fallback"], False)
    eq(audit(root, [msg("claude-haiku-4-5")], HAIKU)["fallback_models"], ["claude-haiku-4-5"])


@test
def synthetic_and_helper_only_logs_are_not_called_pure(root):
    a = audit(root, [init(), msg("<synthetic>"), msg(HAIKU)])
    eq(a["silent_fallback"], False)
    eq(ewr.claude_models_row(a), "claude_models: UNVERIFIED requested=claude-opus-5-6 counts=<synthetic>:1,haiku-5-5:1")


@test
def alias_and_context_tag_resolve(root):
    eq(audit(root, [init(), msg(O56)], "opus")["silent_fallback"], False)
    eq(audit(root, [init(), msg(O55)], "opus")["fallback_models"], [O55])
    eq(audit(root, [init(), msg(O56)], O56 + "[1m]")["silent_fallback"], False)
    eq(audit(root, [init(O55), msg(O55)], O56)["silent_fallback"], True, "init must not override a full ID")


@test
def missing_or_empty_log_gives_no_row(root):
    for a in (ewr.audit_claude_stream_models(root / "absent.jsonl", O56), audit(root, [])):
        eq((a["models_seen"], a["silent_fallback"], ewr.claude_models_row(a)), ({}, False, None))


@test
def row_is_one_bounded_line(root):
    a = audit(root, [msg(f"claude-x\n{i}" + "y" * 300) for i in range(50)])
    row = ewr.claude_models_row(a)
    eq((len(row) <= ewr.LINE_COLS, len(row.splitlines()), row.endswith("...")), (True, 1, True))


@test
def e2e_clean_run_prints_pure_row(root):
    rc, out = run_main(root, [init(), msg(O56), RESULT], "--fail-on-fallback")
    eq(rc, 0)
    eq(model_rows(out), ["claude_models: pure=claude-opus-5-6 counts=opus-5-6:1"])
    has(out, "FINAL ANSWER")


@test
def e2e_fallback_default_keeps_rc0(root):
    rc, out = run_main(root, [init(), msg(O56), msg(O55), RESULT])
    eq(rc, 0)
    eq(len(model_rows(out)), 1)
    has(out, "SILENT_FALLBACK_DETECTED requested=claude-opus-5-6 served=claude-opus-5-5 first_line=3")


@test
def e2e_fail_on_fallback_returns_4(root):
    rc, out = run_main(root, [init(), msg(O5), RESULT], "--fail-on-fallback")
    eq(rc, 4)
    has(out, " rc=0 ")
    has(out, "SILENT_FALLBACK_DETECTED")


@test
def e2e_worker_failure_rc_is_preserved(root):
    rc, out = run_main(root, [init(), msg(O5)], "--fail-on-fallback", worker_rc=7)
    eq(rc, 7)
    has(out, "SILENT_FALLBACK_DETECTED")


@test
def e2e_other_cli_is_untouched(root):
    rc, out = run_main(root, [msg(O5), RESULT], "--fail-on-fallback", cli="qwen", model="qwen4-max")
    eq((rc, model_rows(out)), (0, []))


@test
def e2e_expect_rows_and_bounds_survive(root):
    names = [f"artifact_{i:02d}_{'n' * 30}.bin" for i in range(8)]
    for name in names:
        (root / name).write_bytes(b"x")
    long_result = json.dumps({"type": "result", "result": "\n".join("z" * 150 for _ in range(60))})
    lines = [init(), msg(O5), long_result]
    flags = ["--expect", *[str(root / n) for n in names]]
    _, out = run_main(root, lines, *flags)
    with patch.object(ewr, "claude_models_row", return_value=None):
        _, before = run_main(root, lines, *flags)
    eq([x for x in out.splitlines() if x.startswith("expect:")], [x for x in before.splitlines() if x.startswith("expect:")])
    eq(len(model_rows(out)), 1)
    eq((len(out.splitlines()) <= ewr.MAX_LINES, len(out.rstrip("\n").encode()) <= ewr.MAX_BYTES), (True, True))


@test
def source_hygiene(root):
    for path in (TARGET, Path(__file__).resolve()):
        src = path.read_text(encoding="utf-8")
        eq(sum(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(src))), 0, "assert statements")
        eq(sum(src.count(chr(c)) for c in (0x2013, 0x2014)), 0, "en/em dashes")


def main() -> int:
    failed = 0
    for fn in TESTS:
        with tempfile.TemporaryDirectory(prefix="ewr_fallback_") as tmp:
            try:
                fn(Path(tmp))
                print(f"PASS {fn.__name__}")
            except Exception as exc:
                failed += 1
                print(f"FAIL {fn.__name__}: {type(exc).__name__}: {exc}")
    print(f"{len(TESTS) - failed}/{len(TESTS)} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
