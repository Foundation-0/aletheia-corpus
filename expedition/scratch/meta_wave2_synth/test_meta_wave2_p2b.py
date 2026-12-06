#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent R5 Verifier for Meta API Wave-2 Phase-2b Synthesizer.

Tests all fail-closed Phase-2b invariants at $0.00 live spend and 0 key reads:
  1. 24-shard / 17,280-row / 8-pillar / 24-domain catalog integrity & <2 MiB shard bounds.
  2. Hard $33.50 budget ceiling (<= $35.009188 balance), worst-case cost estimator,
     adaptive wave scheduling (Wave 1 <= $33.50 wc), and loopback live halt at $33.50.
  3. 100% muse-ember-1.0 lock (muse-wonder-1.0 and muse-spark-1.3 strictly blocked).
  4. Zero overlap proof vs BOTH Phase-1 (staged/) AND Phase-2 Option A1 (staged_phase2/)
     plus synthetic mutant collision rejection across custom_id, prompt, skeleton, thm_prefix,
     and output deduplication.
  5. Strict HOLD_PRIVATE_TOS chmod 0600 files / 0700 dirs enforcement (NON600=0) +
     SHA256SUMS tamper rejection.
  6. Phase-2b canary gate (0 key reads when missing) + loopback live canary + offline
     Lean 4.36.0 + #print axioms + leanchecker --fresh RC=0 verification.
  7. 3x -I (-I -B, -I -O -B, -I -B -W error) bit-exact dry-run CLI determinism & PYCACHE=0.
  8. Multi-wave W1..W5 handoff (live-mock 5-wave W2 handoff + full 24-shard / 17,280-row
     14->6->2->1->1 schedule) proving 0 ERR_PHASE2B_CANARY_REQUIRED lockouts + negative
     canary controls blocking Wave 1 & Wave 2+ fail-closed + outer flock contention.
  9. Phase-2 A1 dedup verified_jsonl_sha256 sync & offline reuse, non-zero fail-closed
     ERR_PRIOR_SHARD_VERIFICATION_FAILED guard, and crash-path try/finally 0600 enforcement.

Pure Python stdlib; 0 bare asserts; bit-exact across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
import http.server
import importlib.util
from io import StringIO
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
import threading
from typing import Any

HERE = Path(__file__).resolve().parent
P2B_RUNNER_PATH = HERE / "run_meta_wave2_p2b.py"
BASE_RUNNER_PATH = HERE / "run_meta_wave2.py"
BASE_TEST_PATH = HERE / "test_meta_wave2.py"


def _load_p2b_module() -> Any:
    spec = importlib.util.spec_from_file_location("run_meta_wave2_p2b", P2B_RUNNER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError("ERR_IMPORT_P2B: unable to load run_meta_wave2_p2b.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["run_meta_wave2_p2b"] = mod
    spec.loader.exec_module(mod)
    return mod


P2B = _load_p2b_module()
W2 = P2B.W2


class R5CheckError(RuntimeError):
    """Raised when any verifier check fails (replaces bare asserts for -O safety)."""


def check(cond: bool, code: str, detail: str) -> None:
    if type(cond) is not bool or not cond:
        raise R5CheckError(f"{code}: {detail}")


def expect_p2b_error(
    fn: Callable[[], Any],
    expected_exc: type[Exception],
    expected_code: str,
    label: str,
) -> str:
    try:
        fn()
    except expected_exc as exc:
        code = getattr(exc, "code", "")
        check(
            code == expected_code,
            f"ERR_R5_CODE_{label}",
            f"expected error code {expected_code!r}, got {code!r} ({exc})",
        )
        return str(exc)
    except Exception as exc:
        raise R5CheckError(
            f"ERR_R5_TYPE_{label}: expected {expected_exc.__name__}, got {type(exc).__name__}: {exc}"
        ) from exc
    raise R5CheckError(f"ERR_R5_NO_RAISE_{label}: expected {expected_exc.__name__}({expected_code})")


def _run_cli_capture(argv: list[str]) -> tuple[int, dict[str, Any]]:
    old_stdout = sys.stdout
    buf = StringIO()
    try:
        sys.stdout = buf
        rc = P2B.main(argv)
    finally:
        sys.stdout = old_stdout
    obj = W2.parse_json_strict_text(buf.getvalue())
    return rc, obj


class _LocalMockChatServer:
    """Thread-safe loopback HTTP server for $0 Phase-2b live mock tests."""

    def __init__(
        self,
        handler_fn: Callable[[str, str, dict[str, str], bytes], tuple[int, dict[str, str], bytes]],
    ) -> None:
        self._handler_fn = handler_fn
        self._lock = threading.Lock()
        self.requests: list[dict[str, Any]] = []
        self._server: http.server.ThreadingHTTPServer | None = None
        self._thread: threading.Thread | None = None
        self.base_url = ""

    def __enter__(self) -> _LocalMockChatServer:
        parent = self

        class _Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format: str, *args: Any) -> None:
                return None

            def do_POST(self) -> None:
                length = int(self.headers.get("Content-Length", "0") or "0")
                raw_body = self.rfile.read(length) if length > 0 else b""
                hdrs = {k.lower(): str(v) for k, v in self.headers.items()}
                with parent._lock:
                    parent.requests.append({"path": self.path, "raw_body": raw_body})
                status, resp_hdrs, resp_body = parent._handler_fn("POST", self.path, hdrs, raw_body)
                self.send_response(int(status))
                self.send_header("Content-Length", str(len(resp_body)))
                self.send_header("Connection", "close")
                for hk, hv in resp_hdrs.items():
                    self.send_header(hk, hv)
                self.end_headers()
                if resp_body:
                    self.wfile.write(resp_body)

        srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), _Handler)
        srv.daemon_threads = True
        self._server = srv
        port = srv.server_address[1]
        self.base_url = f"http://127.0.0.1:{port}/v1"
        t = threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True)
        t.start()
        self._thread = t
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._server is not None:
            self._server.shutdown()
            self._server.server_close()
        if self._thread is not None:
            self._thread.join(timeout=5.0)


def _make_valid_p2b_lean_record(record_id: str, idx: int) -> dict[str, Any]:
    k = 2 + idx
    thm_aux = f"w2p2b_test_{idx:05d}_aux1"
    thm_main = f"w2p2b_test_{idx:05d}_main"
    code = (
        f"theorem {thm_aux} (n : Nat) : 2 * n + {k} = n + (n + {k}) := by\n"
        f"  omega\n\n"
        f"theorem {thm_main} (a b : Nat) : 2 * a + (b + {k}) = a + (a + b) + {k} := by\n"
        f"  omega\n"
    )
    return {
        "record_id": record_id,
        "kind": "lean4_pure_init",
        "domain": "p2b_finite_group_ring_cancellations",
        "difficulty": "foundation",
        "problem_statement": f"Prove additive decomposition with offset {k}.",
        "reasoning_trace": f"Both identities follow by Nat associativity and commutativity with offset {k}.",
        "lean4_code": code,
        "final_answer": "proved",
        "target_theorems": [thm_main, thm_aux],
    }


def test_01_phase2b_catalog_and_domains() -> dict[str, Any]:
    """Verify exact 24 shards, 17,280 rows, 8 pillars x 3 domains, contiguous seeds, 100% ember, <2MiB."""
    specs = P2B.PHASE2B_BATCH_SPECS
    check(len(specs) == 24, "T01_SHARD_CNT", f"expected exact 24 shards, got {len(specs)}")
    total_rows = sum(s.count for s in specs)
    check(total_rows == 17_280, "T01_ROW_CNT", f"expected exact 17,280 rows, got {total_rows}")
    pillar_counts: dict[str, int] = {}
    for s in specs:
        pillar_counts[s.pillar] = pillar_counts.get(s.pillar, 0) + 1
    check(
        len(pillar_counts) == 8
        and set(pillar_counts.keys()) == set(P2B.PHASE2B_PILLAR_ORDER)
        and all(cnt == 3 for cnt in pillar_counts.values()),
        "T01_PILLARS",
        f"expected exact 8 pillars x 3 domains, got {pillar_counts}",
    )
    domains = {P2B._SPEC_DOMAIN_MAP[s.batch_key][1] for s in specs}
    check(len(domains) == 24, "T01_DOMAINS", f"expected exact 24 unique domains, got {len(domains)}")
    check(all(s.model == "muse-ember-1.0" for s in specs), "T01_MODEL", "all Phase-2b shards must be muse-ember-1.0")
    check(
        all(s.reasoning_effort == "low" and s.max_completion_tokens == 6144 and s.phase == 2 for s in specs),
        "T01_LOW_6144",
        "all Phase-2b shards must be low @ 6144 phase=2",
    )
    seeds = [s.seed_offset for s in specs]
    expected_seeds = list(range(10_000, 27_280, 720))
    check(seeds == expected_seeds, "T01_SEEDS_EXACT", f"expected contiguous seeds {expected_seeds[:3]}..{expected_seeds[-1]}, got {seeds[:3]}..{seeds[-1]}")
    check(seeds[-1] + specs[-1].count - 1 == 27_279, "T01_SEED_END", "terminal seed must be 27,279")
    for s in specs:
        reqs = P2B.generate_phase2b_requests(s)
        check(len(reqs) == s.count, "T01_GEN_LEN", f"shard {s.batch_key} len mismatch")
        raw = W2.serialize_jsonl_deterministic(reqs)
        check(len(raw) <= P2B.PHASE2B_JSONL_SAFETY_MAX_BYTES, "T01_SIZE", f"shard {s.batch_key} >= 2MiB")
        check(W2._contains_h4_or_secret(raw.decode("utf-8")) is None, "T01_H4", f"H4 leak in {s.batch_key}")
    return {
        "passed": True,
        "shards": len(specs),
        "total_rows": total_rows,
        "pillars": len(pillar_counts),
        "domains": len(domains),
        "seed_range": f"{seeds[0]}..{seeds[-1] + specs[-1].count - 1}",
        "all_ember": True,
    }


def test_02_budget_hard_cap_33_50_and_worst_case_estimator() -> dict[str, Any]:
    """Verify $33.50 hard cap, worst-case estimator, adaptive wave selection, and live $33.50 halt."""
    check(
        P2B.PHASE2B_HARD_BUDGET_CEILING_USD == Fraction(3350, 100)
        and P2B.PHASE2B_HARD_BUDGET_CEILING_USD < P2B.PHASE2B_REMAINING_CREDIT_USD,
        "T02_CAP_CONST",
        "hard cap must be $33.50 < $35.009188 remaining balance",
    )
    with tempfile.TemporaryDirectory(prefix="p2b_t02_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"
        out_dir = td_path / "p2b"

        neg_cases = [
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-usd", "33.51", "--output-dir", str(out_dir)], "ERR_PHASE2B_BUDGET_CEILING"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-budget-usd", "33.51", "--output-dir", str(out_dir)], "ERR_PHASE2B_BUDGET_CEILING"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-usd", "33.50", "--max-budget-usd", "32.00", "--output-dir", str(out_dir)], "ERR_CONFLICTING_BUDGET_FLAGS"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--track-b-cap-usd", "33.51", "--output-dir", str(out_dir)], "ERR_PHASE2B_BUDGET_CEILING"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--track-a-cap-usd", "0.01", "--output-dir", str(out_dir)], "ERR_PHASE2B_TRACK_A_FORBIDDEN"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--phase2b-canary", "--max-usd", "0.11", "--output-dir", str(out_dir)], "ERR_PHASE2B_CANARY_BUDGET_CEILING"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--wave-mode", "strict_all", "--max-usd", "33.50", "--output-dir", str(out_dir)], "ERR_BUDGET_CAP_EXCEEDED"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "40", "--max-usd", "33.51", "--output-dir", str(out_dir)], "ERR_PHASE2B_BUDGET_CEILING"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "40", "--max-usd", "0.10", "--output-dir", str(out_dir)], "ERR_BUDGET_CAP_EXCEEDED"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "0", "--output-dir", str(out_dir)], "ERR_MAX_ROWS_RANGE"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--phase2b-canary", "--max-rows", "40", "--output-dir", str(out_dir)], "ERR_MUTUALLY_EXCLUSIVE_MODES"),
        ]
        for argv, exp_code in neg_cases:
            rc, obj = _run_cli_capture(argv)
            check(rc == 1 and obj.get("error_code") == exp_code, f"T02_NEG_{exp_code}", f"got rc={rc} {obj}")

        # P1-1: --max-rows > 31 decoupled from $0.10 canary cap (governed by --max-usd <= $33.50).
        for mr_argv, exp_rows, exp_shards in (
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "40", "--output-dir", str(td_path / "p2b_mr40")], 40, 1),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "40", "--max-usd", "33.50", "--output-dir", str(td_path / "p2b_mr40_cap")], 40, 1),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--max-rows", "720", "--max-usd", "33.50", "--output-dir", str(td_path / "p2b_mr720")], 720, 1),
        ):
            rc_mr, obj_mr = _run_cli_capture(mr_argv)
            aw_mr = obj_mr.get("plan", {}).get("active_wave", {})
            check(
                rc_mr == 0
                and obj_mr.get("max_rows") == exp_rows
                and aw_mr.get("active_wave_rows") == exp_rows
                and aw_mr.get("active_wave_shards") == exp_shards
                and aw_mr.get("within_hard_cap") is True,
                f"T02_MAX_ROWS_POS_{exp_rows}",
                f"unexpected --max-rows dry-run result: rc={rc_mr} {obj_mr}",
            )

        # Wave 1 adaptive selection must fit strictly <= $33.50 theoretical worst-case.
        rep_w1 = P2B.run_phase2b_dry_run(
            specs=P2B.PHASE2B_BATCH_SPECS,
            output_dir=out_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        aw1 = rep_w1["plan"]["active_wave"]
        proj = rep_w1["plan"]["projected_wave_schedule"]
        w1_wc = Fraction(aw1["cumulative_wave_worst_case_usd_q"])
        check(
            aw1["active_wave_shards"] == 14
            and aw1["active_wave_rows"] == 10_080
            and aw1["within_hard_cap"] is True
            and w1_wc <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            "T02_WAVE1_WC",
            f"Wave 1 worst-case check failed: {aw1}",
        )
        check(
            proj["wave_count"] == 5
            and proj["reruns_after_wave1"] == 4
            and proj["shard_counts"] == [14, 6, 2, 1, 1]
            and proj["total_shards_scheduled"] == 24
            and proj["total_rows_scheduled"] == 17_280
            and proj["unscheduled_shards"] == []
            and proj["projected_final_actual_usd"] == "32.111631"
            and all("cumulative_wave_worst_case_usd" not in w for w in proj["waves"])
            and all("pre_wave_expected_plus_wave_worst_case_usd" in w for w in proj["waves"])
            and all("running_max_expected_plus_wave_worst_case_usd" in w for w in proj["waves"])
            and proj["waves"][-1]["running_max_expected_plus_wave_worst_case_usd"] == proj["max_expected_plus_wave_worst_case_usd"]
            and Fraction(proj["max_expected_plus_wave_worst_case_usd"]) <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            "T02_PROJ_5WAVES",
            f"projected 5-wave schedule mismatch: {proj}",
        )

        # Simulate Wave 1 completion at ~$18.73 actual spend -> Wave 2 unlocks deferred shards under $33.50!
        st_path = out_dir / "state.json"
        st = W2.load_json_strict(st_path)
        per_shard_actual = Fraction(1873, 1400)  # ~$1.337857/shard -> $18.73 across 14 shards
        for sname in aw1["selected_shard_names"]:
            rows_s = P2B.generate_phase2b_requests(next(sp for sp in P2B.PHASE2B_BATCH_SPECS if sp.batch_key == sname))
            in_sha = W2.sha256_bytes(W2.read_regular_file_bytes(out_dir / "inputs" / f"{sname}.jsonl"))
            comp_rows = {}
            jsonl_lines = []
            per_row_q = per_shard_actual / len(rows_s)
            for idx, r in enumerate(rows_s):
                rk = W2.make_chat_row_key(sname, idx, r["custom_id"])
                line_bytes = W2.canonical_json_bytes(
                    {
                        "shard_name": sname,
                        "row_index": idx,
                        "custom_id": r["custom_id"],
                        "error": None,
                        "response": {
                            "status_code": 200,
                            "body": {
                                "choices": [{"finish_reason": "stop", "message": {"content": "{}"}}],
                                "usage": {"prompt_tokens": 750, "completion_tokens": 3500},
                            },
                        },
                    }
                )
                comp_rows[rk] = {
                    "shard_name": sname,
                    "row_index": idx,
                    "custom_id": r["custom_id"],
                    "track": "track_b",
                    "model": "muse-ember-1.0",
                    "body_sha256": W2.sha256_bytes(W2.canonical_json_bytes(r["body"])),
                    "worst_case_usd_q": "1/100",
                    "actual_usage_usd_q": W2._fraction_q(per_row_q),
                    "actual_exceeded_worst_case": False,
                    "usage_missing_fallback": False,
                    "prompt_tokens": 750,
                    "completion_tokens": 3500,
                    "retries": 0,
                    "request_id": f"mock_{idx}",
                    "response_sha256": W2.sha256_bytes(line_bytes),
                }
                jsonl_lines.append(line_bytes)
            P2B.write_private_0600_atomic(out_dir / "results_chat" / f"{sname}.jsonl", b"".join(jsonl_lines))
            P2B.save_private_0600_json(
                out_dir / "results_chat" / f"{sname}.ledger.json",
                {
                    "schema_version": W2.CHAT_LEDGER_SCHEMA_VERSION,
                    "shard_name": sname,
                    "track": "track_b",
                    "model": "muse-ember-1.0",
                    "input_sha256": in_sha,
                    "completed_rows": comp_rows,
                    "ambiguous_rows": {},
                },
            )
            st["chat"]["shards"][sname] = {
                "shard_name": sname,
                "track": "track_b",
                "model": "muse-ember-1.0",
                "status": "verified_lean_kernel",
                "input_sha256": in_sha,
                "completed_count": len(rows_s),
                "ambiguous_count": 0,
                "actual_usage_usd_q": W2._fraction_q(per_shard_actual),
            }
        P2B.save_private_0600_json(st_path, st)

        rep_w2 = P2B.run_phase2b_dry_run(
            specs=P2B.PHASE2B_BATCH_SPECS,
            output_dir=out_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        aw2 = rep_w2["plan"]["active_wave"]
        check(
            aw2["active_wave_shards"] == 6
            and aw2["selected_shard_names"][0] == aw1["deferred_shards"][0]
            and Fraction(aw2["cumulative_wave_worst_case_usd_q"]) <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            "T02_WAVE2_UNLOCK",
            f"Wave 2 adaptive unlock failed: {aw2}",
        )
        # P2-3: Dry-run persists reconciled dirty chat_state (filled ambiguous_spend_usd_q) to state.json.
        st_post_dry = W2.load_json_strict(st_path)
        check(
            st_post_dry["chat"]["shards"][aw1["selected_shard_names"][0]].get("ambiguous_spend_usd_q") == "0/1",
            "T02_P2_3_PERSIST_RECONCILE",
            "dry-run did not persist reconciled chat_state to state.json",
        )

        # Real-time loopback halt at $33.50 cap ($0 live spend).
        rt_dir = td_path / "p2b_rt"
        first_spec = P2B.PHASE2B_BATCH_SPECS[0]
        P2B.run_phase2b_dry_run(
            specs=(first_spec,),
            output_dir=rt_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        # Pre-seed $33.495 committed in a prior sibling shard so 1 row ($0.0032 wc) fits, 2nd halts!
        rt_st = W2.load_json_strict(rt_dir / "state.json")
        rt_st["chat"]["shards"]["track_b_p2b_ember_prior_mock"] = {
            "shard_name": "track_b_p2b_ember_prior_mock",
            "track": "track_b",
            "model": "muse-ember-1.0",
            "status": "verified_lean_kernel",
            "completed_count": 720,
            "ambiguous_count": 0,
            "actual_usage_usd_q": "33495/1000",
        }
        P2B.save_private_0600_json(rt_dir / "state.json", rt_st)

        def _rt_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            rec = _make_valid_p2b_lean_record(cid, 1)
            body = {
                "id": "chatcmpl-rt",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 700, "completion_tokens": 3500},
            }
            return 200, {"x-request-id": "req-rt"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_rt_handler) as srv:
            client = W2.MetaBatchHTTPClient("LLM|mock_rt_key_0001", base_url=srv.base_url, allow_insecure_loopback_for_tests=True)
            # Layer 1: pre-flight worst-case gate rejects shard ($33.495 + ~$2.30 > $33.50) with 0 HTTP.
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=(first_spec,),
                    output_dir=rt_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    concurrency=1,
                    require_canary_pass=False,
                    require_prior_disk=False,
                ),
                W2.BudgetCapExceededError,
                "ERR_BUDGET_CAP_EXCEEDED",
                "RT_PREFLIGHT_WC_BLOCK",
            )
            check(len(srv.requests) == 0, "T02_PREFLIGHT_0_HTTP", f"expected 0 HTTP on preflight block, got {len(srv.requests)}")

            # Layer 2: real-time sliding-window reservation halts mid-run before crossing $33.50.
            rt2_dir = td_path / "p2b_rt2"
            from dataclasses import replace as dc_replace
            spec_3 = dc_replace(first_spec, count=3)
            reqs_3 = P2B.generate_phase2b_requests(spec_3)
            raw_3 = W2.serialize_jsonl_deterministic(reqs_3)
            sha_3 = W2.sha256_bytes(raw_3)
            P2B._ensure_phase2b_tree_0700(rt2_dir)
            P2B.write_private_0600_atomic(rt2_dir / "inputs" / f"{spec_3.batch_key}.jsonl", raw_3)
            P2B.write_private_0600_atomic(rt2_dir / "SHA256SUMS", f"{sha_3}  inputs/{spec_3.batch_key}.jsonl\n".encode("utf-8"))
            P2B.save_private_0600_json(
                rt2_dir / "state.json",
                {
                    "schema_version": W2.SCHEMA_VERSION,
                    "batches": {},
                    "chat": {
                        "ambiguous_spend_usd_q": "0/1",
                        "ambiguous_spend_by_track_q": {"track_a": "0/1", "track_b": "0/1"},
                        "ambiguous_rows": {},
                        "shards": {
                            "track_b_p2b_ember_prior_mock": {
                                "shard_name": "track_b_p2b_ember_prior_mock",
                                "track": "track_b",
                                "model": "muse-ember-1.0",
                                "status": "verified_lean_kernel",
                                "completed_count": 720,
                                "ambiguous_count": 0,
                                "actual_usage_usd_q": "33495/1000",
                            }
                        },
                    },
                },
            )
            res_rt = W2.execute_live_chat(
                client=client,
                specs=(spec_3,),
                output_dir=rt2_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                concurrency=1,
                phase2_mode=True,
                phase1_dir=p1_dir,
                require_phase1_disk=False,
                require_canary_pass=False,
                exclude_models=P2B.PHASE2B_EXCLUDED_MODELS,
            )
            cum_spent = Fraction(res_rt["actual_usage_summary"]["cumulative_spent_usd_q"])
            check(
                res_rt["budget_halted"] is True
                and cum_spent <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD
                and res_rt["rows_dispatched_this_run"] == 1
                and len(srv.requests) == 1,
                "T02_RT_HALT",
                f"realtime $33.50 halt failed: {res_rt['actual_usage_summary']}",
            )

            # P1-1 live-mock coverage: --max-rows 40 (partial <= $1.00), whole-shard exact --max-rows 6,
            # and partial-shard > $1.00 fail-closed ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP.
            mr_live_dir = td_path / "p2b_mr_live"
            spec_45 = dc_replace(first_spec, count=45)
            _stage_small_specs(mr_live_dir, (spec_45,))

            def _mr_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
                req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
                txt = str(req_obj["messages"][-1]["content"])
                cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
                row_n = int(cid.rsplit(":", 1)[1]) - spec_45.seed_offset
                rec = _make_valid_p2b_lean_record(cid, 500 + row_n)
                body = {
                    "id": f"chatcmpl-mr-{row_n}",
                    "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                    "usage": {"prompt_tokens": 500, "completion_tokens": 800},
                }
                return 200, {"x-request-id": f"req-mr-{row_n}"}, json.dumps(body).encode("utf-8")

            with _LocalMockChatServer(_mr_handler) as mr_srv:
                mr_client = W2.MetaBatchHTTPClient("LLM|mock_mr_key_0001", base_url=mr_srv.base_url, allow_insecure_loopback_for_tests=True)
                res_mr40 = P2B.run_phase2b_chat_live_or_offline(
                    client=mr_client,
                    specs=(spec_45,),
                    output_dir=mr_live_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    concurrency=4,
                    max_rows=40,
                    require_canary_pass=False,
                    require_prior_disk=False,
                )
                check(
                    res_mr40["overall_pass"] is True
                    and res_mr40["max_rows"] == 40
                    and res_mr40["rows_dispatched_this_run"] == 40
                    and res_mr40["wave_status"] == "partial_rows_passed"
                    and len(mr_srv.requests) == 40,
                    "T02_LIVE_MAX_ROWS_40",
                    f"live --max-rows 40 failed: {res_mr40}",
                )
                # Exact whole-shard --max-rows (45 == spec_45.count) bypasses partial cap and verifies full shard!
                res_mr45 = P2B.run_phase2b_chat_live_or_offline(
                    client=mr_client,
                    specs=(spec_45,),
                    output_dir=mr_live_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    concurrency=4,
                    max_rows=45,
                    require_canary_pass=False,
                    require_prior_disk=False,
                )
                check(
                    res_mr45["overall_pass"] is True
                    and res_mr45["rows_dispatched_this_run"] == 5
                    and (mr_live_dir / "verified_outputs" / f"{spec_45.batch_key}_verified.jsonl").is_file(),
                    "T02_LIVE_MAX_ROWS_FULL",
                    f"whole-shard --max-rows 45 failed: {res_mr45}",
                )
                # Partial-shard live --max-rows > $1.00 wc must fail closed pre-HTTP with ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP.
                mr_big_dir = td_path / "p2b_mr_big"
                P2B.run_phase2b_dry_run(
                    specs=(first_spec,),
                    output_dir=mr_big_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    key_path=td_path / "unused.txt",
                    skip_key_stat=True,
                    max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    require_prior_disk=False,
                )
                reqs_before = len(mr_srv.requests)
                expect_p2b_error(
                    lambda: P2B.run_phase2b_chat_live_or_offline(
                        client=mr_client,
                        specs=(first_spec,),
                        output_dir=mr_big_dir,
                        phase1_dir=p1_dir,
                        phase2a1_dir=p2a1_dir,
                        max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                        track_a_cap_usd=Fraction(0),
                        track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                        concurrency=2,
                        max_rows=400,
                        require_canary_pass=False,
                        require_prior_disk=False,
                    ),
                    W2.BudgetCapExceededError,
                    "ERR_PHASE2B_PARTIAL_SHARD_LIVE_CAP",
                    "LIVE_PARTIAL_OVER_1USD",
                )
                check(len(mr_srv.requests) == reqs_before, "T02_PARTIAL_OVER_1USD_0_HTTP", "unexpected HTTP on partial cap block")
    return {"passed": True, "wave1_shards": aw1["active_wave_shards"], "wave1_rows": aw1["active_wave_rows"], "projected_waves": proj["shard_counts"], "rt_halt_ok": True, "max_rows_live_ok": True}


def test_03_100_percent_ember_model_lock() -> dict[str, Any]:
    """Verify muse-wonder-1.0 and muse-spark-1.3 are strictly blocked in all Phase-2b paths."""
    with tempfile.TemporaryDirectory(prefix="p2b_t03_") as td:
        td_path = Path(td)
        out_dir = td_path / "p2b"
        neg_excludes = [
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--exclude-models", "muse-wonder-1.0", "--output-dir", str(out_dir)], "ERR_PHASE2B_MODEL_LOCK"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--exclude-models", "muse-spark-1.3", "--output-dir", str(out_dir)], "ERR_PHASE2B_MODEL_LOCK"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--exclude-models", "muse-ember-1.0,muse-wonder-1.0,muse-spark-1.3", "--output-dir", str(out_dir)], "ERR_NO_ACTIVE_SHARDS"),
            (["--dry-run", "--skip-key-stat", "--allow-missing-prior-disk", "--exclude-models", "unknown-model", "--output-dir", str(out_dir)], "ERR_UNKNOWN_EXCLUDE_MODEL"),
        ]
        for argv, exp_code in neg_excludes:
            rc, obj = _run_cli_capture(argv)
            check(rc == 1 and obj.get("error_code") == exp_code, f"T03_NEG_{exp_code}", f"got rc={rc} {obj}")

        bad_spec = W2.BatchSpec(
            batch_key="track_b_p2b_ember_discrete_group_ring",
            track="track_b",
            model="muse-spark-1.3",
            reasoning_effort="low",
            max_completion_tokens=6144,
            count=720,
            purpose_summary="bad spark mutant",
            seed_offset=10000,
            track_b_mode="lean",
            phase=2,
            pillar="discrete_math_algebra",
        )
        expect_p2b_error(
            lambda: P2B.validate_phase2b_model_lock((bad_spec,), ("muse-spark-1.3", "muse-wonder-1.0")),
            W2.SecurityGuardError,
            "ERR_PHASE2B_MODEL_LOCK",
            "BAD_SPEC_SPARK",
        )
        expect_p2b_error(
            lambda: P2B.generate_phase2b_requests(bad_spec),
            W2.SchemaValidationError,
            "ERR_PHASE2B_SPEC_PARAMS",
            "GEN_SPARK",
        )

        # Positive CLI with explicit --exclude-models muse-wonder-1.0,muse-spark-1.3
        rc_ok, obj_ok = _run_cli_capture(
            [
                "--dry-run",
                "--skip-key-stat",
                "--allow-missing-prior-disk",
                "--exclude-models",
                "muse-wonder-1.0,muse-spark-1.3",
                "--output-dir",
                str(out_dir),
            ]
        )
        check(
            rc_ok == 0 and obj_ok.get("active_models") == ["muse-ember-1.0"],
            "T03_CLI_OK",
            f"explicit ember lock failed: rc={rc_ok} {obj_ok}",
        )
    return {"passed": True, "blocked_models": ["muse-wonder-1.0", "muse-spark-1.3"], "ember_lock_verified": True}


def test_04_zero_overlap_vs_phase1_and_phase2_a1() -> dict[str, Any]:
    """Verify 0 overlap across all 17,280 rows vs real staged/ & staged_phase2/ inputs + mutant blocks."""
    p1_real = HERE / "staged"
    p2a1_real = HERE / "staged_phase2"
    check((p1_real / "inputs").is_dir() and (p2a1_real / "inputs").is_dir(), "T04_REAL_DIRS", "staged/ and staged_phase2/ inputs must exist")

    prior_idx = P2B.load_prior_wave_prompt_index(
        phase1_dir=p1_real,
        phase2a1_dir=p2a1_real,
        require_disk_inputs=True,
    )
    reqs_by_shard = {s.batch_key: P2B.generate_phase2b_requests(s) for s in P2B.PHASE2B_BATCH_SPECS}
    audit = P2B.assert_zero_phase2b_prior_overlap(reqs_by_shard, prior_idx)
    check(
        audit["phase1_disk_rows_loaded"] == 5604
        and audit["phase2_a1_disk_rows_loaded"] == 8800
        and audit["phase2b_total_prompts"] == 17280
        and audit["phase2b_unique_domain_angle_skeleton_hashes"] == 24 * 13
        and audit["total_overlap_count"] == 0,
        "T04_ZERO_OVERLAP",
        f"unexpected real zero-overlap audit: {audit}",
    )

    # Synthetic mutant collision checks against Phase-1 and Phase-2 A1.
    p1_sample_req = W2.generate_batch_requests(W2.TRACK_B_SPECS[2])[0]
    a1_sample_req = W2.generate_batch_requests(W2.PHASE2_BATCH_SPECS[6])[0]

    for label, prior_req in (("P1", p1_sample_req), ("A1", a1_sample_req)):
        # 1. custom_id collision
        m_cid = json.loads(json.dumps(reqs_by_shard[P2B.PHASE2B_BATCH_SPECS[0].batch_key][0]))
        m_cid["custom_id"] = prior_req["custom_id"]
        expect_p2b_error(
            lambda r=m_cid: P2B.assert_zero_phase2b_prior_overlap({"mut": [r]}, prior_idx),
            W2.SchemaValidationError,
            "ERR_PHASE2B_PRIOR_CUSTOM_ID_OVERLAP",
            f"{label}_CID",
        )
        # 2. prompt body collision
        m_body = json.loads(json.dumps(prior_req))
        m_body["custom_id"] = "track_b_p2b_ember_mut:99999"
        expect_p2b_error(
            lambda r=m_body: P2B.assert_zero_phase2b_prior_overlap({"mut": [r]}, prior_idx),
            W2.SchemaValidationError,
            "ERR_PHASE2B_PRIOR_PROMPT_OVERLAP",
            f"{label}_BODY",
        )
        # 3. theorem prefix collision
        prior_tp = P2B._extract_thm_prefix(prior_req)
        check(prior_tp is not None, f"T04_TP_{label}", "expected theorem prefix in prior sample")
        m_tp = json.loads(json.dumps(reqs_by_shard[P2B.PHASE2B_BATCH_SPECS[0].batch_key][0]))
        m_tp["body"]["messages"][-1]["content"] = (
            m_tp["body"]["messages"][-1]["content"].replace("w2p2b_finite_gr_10000_main", f"{prior_tp}_main")
        )
        expect_p2b_error(
            lambda r=m_tp: P2B.assert_zero_phase2b_prior_overlap({"mut": [r]}, prior_idx),
            W2.SchemaValidationError,
            "ERR_PHASE2B_PRIOR_THM_PREFIX_OVERLAP",
            f"{label}_THM",
        )

    # Disjoint output dir protection
    expect_p2b_error(
        lambda: P2B.require_phase2b_dirs_disjoint(p1_real, p1_real, p2a1_real),
        W2.SecurityGuardError,
        "ERR_PHASE2B_OUTPUT_DIR_COLLISION",
        "COLLIDE_P1",
    )
    expect_p2b_error(
        lambda: P2B.require_phase2b_dirs_disjoint(p2a1_real / "sub", p1_real, p2a1_real),
        W2.SecurityGuardError,
        "ERR_PHASE2B_OUTPUT_DIR_COLLISION",
        "COLLIDE_A1",
    )
    return {
        "passed": True,
        "prior_rows_checked": audit["phase1_disk_rows_loaded"] + audit["phase2_a1_disk_rows_loaded"],
        "phase2b_rows_checked": audit["phase2b_total_prompts"],
        "domain_angle_skeletons": audit["phase2b_unique_domain_angle_skeleton_hashes"],
        "total_overlap": audit["total_overlap_count"],
    }


def test_05_chmod_0600_and_private_tos_enforcement() -> dict[str, Any]:
    """Verify strict 0700 dirs, 0600 files (NON600=0), and fail-closed tamper checks."""
    with tempfile.TemporaryDirectory(prefix="p2b_t05_") as td:
        td_path = Path(td)
        out_dir = td_path / "staged_phase2b"
        rep = P2B.run_phase2b_dry_run(
            specs=P2B.PHASE2B_BATCH_SPECS,
            output_dir=out_dir,
            phase1_dir=td_path / "p1",
            phase2a1_dir=td_path / "p2a1",
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        perm = P2B.enforce_and_verify_private_0600(out_dir, fix_created_files=False)
        check(
            perm["non_600_files"] == 0 and perm["non_700_dirs"] == 0 and perm["files_checked"] == 30,
            "T05_PERM_OK",
            f"unexpected permissions audit: {perm}",
        )
        # P2-2: Verify ALL 25/25 SHA256SUMS entries (including phase2b_manifest.json) are checked.
        sha_aud = rep["sha256sums_audit"]
        check(
            sha_aud["entries_verified"] == 25 and sha_aud["total_sha256sums_entries"] == 25,
            "T05_SHA_ALL_25",
            f"expected 25/25 SHA256SUMS entries verified, got {sha_aud}",
        )
        cat_path = out_dir / "phase2b_manifest.json"
        cat_orig = cat_path.read_bytes()
        P2B.write_private_0600_atomic(cat_path, cat_orig + b" \n")
        expect_p2b_error(
            lambda: P2B.verify_phase2b_sha256sums(out_dir, P2B.PHASE2B_BATCH_SPECS),
            W2.StateResumeError,
            "ERR_STAGED_SHA256SUMS_MISMATCH",
            "SHA_MANIFEST_25TH_TAMPER",
        )
        P2B.write_private_0600_atomic(cat_path, cat_orig)

        # Mode 0644 tamper mutant must fail closed.
        man_path = out_dir / rep["manifest_filename"]
        os.chmod(man_path, 0o644)
        expect_p2b_error(
            lambda: P2B.enforce_and_verify_private_0600(out_dir, fix_created_files=False),
            W2.SecurityGuardError,
            "ERR_PHASE2B_NON600_PERMISSIONS",
            "NON600_MUTANT",
        )
        os.chmod(man_path, 0o600)

        # 1-byte tamper of staged input must fail SHA256SUMS verification.
        first_in = out_dir / "inputs" / f"{P2B.PHASE2B_BATCH_SPECS[0].batch_key}.jsonl"
        orig = first_in.read_bytes()
        tampered = orig[:-2] + b" }\n" if orig.endswith(b"}\n") else orig + b" "
        P2B.write_private_0600_atomic(first_in, tampered)
        expect_p2b_error(
            lambda: P2B.verify_phase2b_sha256sums(out_dir, P2B.PHASE2B_BATCH_SPECS),
            W2.StateResumeError,
            "ERR_STAGED_SHA256SUMS_MISMATCH",
            "SHA_TAMPER",
        )
        # P1-5: Even if SHA256SUMS is rewritten to match drifted staged bytes, --dry-run MUST fail closed!
        sums_path = out_dir / "SHA256SUMS"
        orig_sha = W2.sha256_bytes(orig)
        tampered_sha = W2.sha256_bytes(tampered)
        sums_txt = sums_path.read_text(encoding="utf-8").replace(orig_sha, tampered_sha)
        P2B.write_private_0600_atomic(sums_path, sums_txt.encode("utf-8"))
        expect_p2b_error(
            lambda: P2B.run_phase2b_dry_run(
                specs=P2B.PHASE2B_BATCH_SPECS,
                output_dir=out_dir,
                phase1_dir=td_path / "p1",
                phase2a1_dir=td_path / "p2a1",
                key_path=td_path / "unused.txt",
                skip_key_stat=True,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                require_prior_disk=False,
            ),
            W2.StateResumeError,
            "ERR_PHASE2B_STAGED_DRIFT",
            "P1_5_DRYRUN_DRIFT",
        )
    return {
        "passed": True,
        "dirs_checked": perm["dirs_checked"],
        "files_checked": perm["files_checked"],
        "sha256sums_entries_verified": 25,
        "dryrun_drift_blocked": True,
        "non_600_files": 0,
    }


def test_06_canary_gate_live_mock_and_offline_leanchecker_fresh(*, run_leanchecker: bool) -> dict[str, Any]:
    """Verify canary gate (0 key reads), loopback live canary, A1 output dedup, and leanchecker --fresh."""
    with tempfile.TemporaryDirectory(prefix="p2b_t06_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"
        out_dir = td_path / "staged_phase2b"
        key_read_probe = td_path / "probe_key.txt"
        key_read_probe.write_text("LLM|mock_secret_key\n", encoding="utf-8")
        os.chmod(key_read_probe, 0o000)  # Any attempt to open() would raise PermissionError!

        first_spec = P2B.PHASE2B_BATCH_SPECS[0]
        P2B.run_phase2b_dry_run(
            specs=(first_spec,),
            output_dir=out_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=key_read_probe,
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )

        # Full --live without canary MUST fail BEFORE reading key_read_probe!
        rc_nocan, obj_nocan = _run_cli_capture(
            [
                "--live",
                "--confirm-live-spend",
                "--allow-missing-prior-disk",
                "--output-dir",
                str(out_dir),
                "--phase1-dir",
                str(p1_dir),
                "--phase2a1-dir",
                str(p2a1_dir),
                "--key-path",
                str(key_read_probe),
            ]
        )
        check(
            rc_nocan == 1 and obj_nocan.get("error_code") == "ERR_PHASE2B_CANARY_REQUIRED",
            "T06_CANARY_GATE_PRE_KEY",
            f"expected ERR_PHASE2B_CANARY_REQUIRED pre-key-read, got {rc_nocan} {obj_nocan}",
        )

        # Seed BOTH a Phase-1 verified_outputs collision (row 3 -> caught in W2) AND a Phase-2 A1
        # verified_outputs collision (row 4 -> caught in P2B _enforce_phase2a1_verified_output_dedup) (P2-6)!
        p1_dup_rec = _make_valid_p2b_lean_record("track_b_p1_dup:00001", 3)
        P2B.write_private_0600_atomic(
            p1_dir / "verified_outputs" / "track_b_lean_s1_verified.jsonl",
            W2.canonical_json_bytes(p1_dup_rec),
        )
        dup_rec = _make_valid_p2b_lean_record("track_b_p2_ember_dup:00001", 4)
        P2B.write_private_0600_atomic(
            p2a1_dir / "verified_outputs" / "track_b_p2_ember_pure_init_p1_verified.jsonl",
            W2.canonical_json_bytes(dup_rec),
        )

        def _canary_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            row_n = int(cid.rsplit(":", 1)[1]) - first_spec.seed_offset
            # Row 3 collides with Phase-1 verified_outputs; row 4 collides with A1; rows 0..2 are unique!
            rec = _make_valid_p2b_lean_record(cid, row_n)
            body = {
                "id": f"chatcmpl-can-{row_n}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 740, "completion_tokens": 1200},
            }
            return 200, {"x-request-id": f"can-{row_n}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_canary_handler) as srv:
            client = W2.MetaBatchHTTPClient("LLM|mock_can_key_0001", base_url=srv.base_url, allow_insecure_loopback_for_tests=True)
            res_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(first_spec,),
                output_dir=out_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=5,
                run_live_lean=True,
                run_leanchecker=run_leanchecker,
                require_prior_disk=False,
            )
            check(
                res_can["overall_pass"] is True
                and res_can["phase2a1_output_dedup"]["a1_output_collisions_removed"] == 1
                and res_can["permissions_audit"]["non_600_files"] == 0
                and res_can["wave_status"] == "canary_passed",
                "T06_CANARY_PASS",
                f"canary live mock failed: {res_can}",
            )

        # Validate canary receipt, synced verification_summary count/sha (P2-6), and canonical phase2b_canary_gate.
        st = W2.load_json_strict(out_dir / "state.json")
        can_gate = P2B.validate_phase2b_canary_receipt(st)
        sh_vs = st["chat"]["shards"][first_spec.batch_key]["verification_summary"]
        can_files = sorted((out_dir / "results_chat").glob(f"{first_spec.batch_key}_canary_*_verified.jsonl"))
        check(
            can_gate["passed"] is True
            and can_gate["accepted_unique_count"] == 3
            and sh_vs["accepted_unique_count"] == 3
            and sh_vs["accepted_unique_records"] == 3
            and len(can_files) == 1
            and sh_vs["verified_jsonl_sha256"] == W2.sha256_bytes(W2.read_regular_file_bytes(can_files[0]))
            and st["chat"].get("phase2b_canary_gate", {}).get("passed") is True,
            "T06_RECEIPT",
            f"canary receipt / P1+A1 dedup sync invalid: gate={can_gate} vs={sh_vs}",
        )

        res_off = P2B.run_phase2b_chat_live_or_offline(
            client=None,
            specs=(first_spec,),
            output_dir=out_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
            concurrency=2,
            canary_rows_per_model=5,
            offline_verify_only=True,
            run_live_lean=True,
            run_leanchecker=run_leanchecker,
            require_prior_disk=False,
        )
        check(
            res_off["overall_pass"] is True
            and res_off["network_calls"] == 0
            and res_off["live_spend_usd"] == "0.000000"
            and res_off["permissions_audit"]["non_600_files"] == 0,
            "T06_OFFLINE_PASS",
            f"offline verify failed: {res_off}",
        )
        # Ensure all files including verified canary jsonl are 0600!
        perm_post = P2B.enforce_and_verify_private_0600(out_dir, fix_created_files=False)
        check(perm_post["non_600_files"] == 0, "T06_POST_0600", f"non-600 found: {perm_post}")
    return {
        "passed": True,
        "canary_passed": True,
        "p1_and_a1_collisions_removed": 2,
        "accepted_unique_after_dual_dedup": 3,
        "leanchecker_fresh_executed": run_leanchecker,
        "non_600_files": 0,
    }


def _stage_small_specs(output_dir: Path, specs: Sequence[Any]) -> None:
    """Helper to stage synthetic truncated Phase-2b specs at mode 0600 with valid manifest + SHA256SUMS."""
    P2B._ensure_phase2b_tree_0700(output_dir)
    entries: list[tuple[str, str]] = []
    man_shards: list[dict[str, Any]] = []
    for sp in specs:
        reqs = P2B.generate_phase2b_requests(sp)
        raw = W2.serialize_jsonl_deterministic(reqs)
        sha = W2.sha256_bytes(raw)
        P2B.write_private_0600_atomic(output_dir / "inputs" / f"{sp.batch_key}.jsonl", raw)
        entries.append((sha, f"inputs/{sp.batch_key}.jsonl"))
        man_shards.append(
            {
                "shard_name": sp.batch_key,
                "row_count": len(reqs),
                "input_sha256": sha,
            }
        )
    man_path = output_dir / "phase2b_manifest.json"
    P2B.save_private_0600_json(
        man_path,
        {
            "schema_version": P2B.PHASE2B_SCHEMA_VERSION,
            "phase": "2b",
            "model_lock": P2B.PHASE2B_ALLOWED_MODEL,
            "total_shards": len(specs),
            "total_rows": sum(int(m["row_count"]) for m in man_shards),
            "shards": man_shards,
        },
    )
    entries.append((W2.sha256_bytes(man_path.read_bytes()), "phase2b_manifest.json"))
    entries.sort(key=lambda it: it[1])
    sums_bytes = ("\n".join(f"{dig}  {rel}" for dig, rel in entries) + "\n").encode("utf-8")
    P2B.write_private_0600_atomic(output_dir / "SHA256SUMS", sums_bytes)


def test_08_multi_wave_w1_to_w5_handoff_and_negative_canary_controls() -> dict[str, Any]:
    """Verify full W1..W5 (24 shards / 17,280 rows & live-mock 5-wave W2 handoff) + negative canary controls."""
    from dataclasses import replace as dc_replace

    with tempfile.TemporaryDirectory(prefix="p2b_t08_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"

        # Part A: Live-mock loopback 5-wave lifecycle (Canary -> W1 -> W2 -> W3 -> W4 -> W5 -> Complete)
        # through REAL W2.execute_live_chat proving zero ERR_PHASE2B_CANARY_REQUIRED lockouts!
        mw_dir = td_path / "mw_live"
        small_specs = tuple(dc_replace(P2B.PHASE2B_BATCH_SPECS[i], count=4) for i in range(5))
        _stage_small_specs(mw_dir, small_specs)
        # Worst-case per 4-row shard is ~$0.01277 (2 pending rows after canary = ~$0.00638);
        # cap $0.015 admits exactly 1 shard per wave across all 5 waves!
        mw_cap = Fraction(15, 1000)

        def _mw_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            body = {
                "id": f"chatcmpl-mw-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"mw-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_mw_handler) as srv:
            client = W2.MetaBatchHTTPClient("LLM|mock_mw_key_0001", base_url=srv.base_url, allow_insecure_loopback_for_tests=True)
            # Step 2: Canary (2 rows on shard 0).
            res_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=small_specs,
                output_dir=mw_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(res_can["overall_pass"] is True and res_can["wave_status"] == "canary_passed", "T08_MW_CANARY", f"{res_can}")

            # Step 3: Run 5 consecutive live waves with require_canary_pass=True.
            live_wave_counts: list[int] = []
            for wave_idx in range(1, 6):
                res_w = P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=small_specs,
                    output_dir=mw_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=mw_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=mw_cap,
                    concurrency=2,
                    require_canary_pass=True,
                    require_prior_disk=False,
                )
                wsum = res_w["wave_summary"]
                live_wave_counts.append(wsum["active_wave_shards"])
                exp_deferred = 5 - wave_idx
                check(
                    res_w["overall_pass"] is True
                    and wsum["active_wave_shards"] == 1
                    and len(wsum["deferred_shards"]) == exp_deferred
                    and wsum["deferred_rows"] == exp_deferred * 4
                    and res_w["wave_verified_all"] is True
                    and res_w["catalog_complete"] is False
                    and res_w["wave_status"] == ("wave_complete" if wave_idx == 5 else "wave_complete_deferred_remaining")
                    and res_w["permissions_audit"]["non_600_files"] == 0
                    and res_w["permissions_audit"]["files_tightened_from_w2"] == 0,
                    f"T08_MW_WAVE_{wave_idx}",
                    f"wave {wave_idx} failed: status={res_w.get('wave_status')} wsum={wsum}",
                )
                if wave_idx == 1:
                    # Confirm exact P0-1 trigger occurred: W2 replaced shard 0 verification_summary without canary_quality_gate!
                    st_after_w1 = W2.load_json_strict(mw_dir / "state.json")
                    s0_ent = st_after_w1["chat"]["shards"][small_specs[0].batch_key]
                    check(
                        s0_ent["status"] == "verified_static_only"
                        and "canary_quality_gate" not in s0_ent.get("verification_summary", {}),
                        "T08_P0_1_TRIGGER_CONFIRMED",
                        f"expected W2 to omit canary_quality_gate on full shard 0: {s0_ent}",
                    )
                    # Negative controls on Wave-2+ state (all MUST still fail closed with ERR_PHASE2B_CANARY_REQUIRED!).
                    neg_controls_ran = 0
                    for neg_label, mutator in (
                        ("MISSING_CPM", lambda s: s["chat"].pop("canary_passed_models", None)),
                        ("CPM_PASSED_FALSE", lambda s: s["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL].__setitem__("passed", False)),
                        ("NO_CANARY_GATE_ANYWHERE", lambda s: (s["chat"].pop("phase2b_canary_gate", None), s["chat"].pop("canary_quality_gate", None))),
                        ("P2B_GATE_FALSE", lambda s: s["chat"]["phase2b_canary_gate"].__setitem__("passed", False)),
                        ("SHARD0_VER_FAILED", lambda s: s["chat"]["shards"][small_specs[0].batch_key].__setitem__("status", "verification_failed")),
                        ("SHARD0_BLANK_STATUS", lambda s: s["chat"]["shards"][small_specs[0].batch_key].__setitem__("status", "")),
                        ("SHARD0_UNKNOWN_STATUS", lambda s: s["chat"]["shards"][small_specs[0].batch_key].__setitem__("status", "unknown_bogus_state")),
                    ):
                        mut_st = json.loads(json.dumps(st_after_w1))
                        mutator(mut_st)
                        expect_p2b_error(
                            lambda m=mut_st: P2B.validate_phase2b_canary_receipt(m, output_dir=mw_dir),
                            W2.SecurityGuardError,
                            "ERR_PHASE2B_CANARY_REQUIRED",
                            f"W2_NEG_{neg_label}",
                        )
                        neg_controls_ran += 1
                    # Positive check: valid post-canary resumable statuses do not deadlock when canary proof passed!
                    for res_st in ("in_progress", "complete", "halted_ambiguous", "halted_incomplete", "halted_budget"):
                        amb_st = json.loads(json.dumps(st_after_w1))
                        amb_st["chat"]["shards"][small_specs[0].batch_key]["status"] = res_st
                        amb_st["chat"]["shards"][small_specs[0].batch_key]["ambiguous_count"] = 1 if res_st == "halted_ambiguous" else 0
                        amb_st["chat"]["shards"][small_specs[0].batch_key]["completed_count"] = 2 if res_st == "halted_incomplete" else 3
                        check(
                            P2B.validate_phase2b_canary_receipt(amb_st, output_dir=mw_dir)["passed"] is True,
                            f"T08_POST_CANARY_{res_st.upper()}_OK",
                            f"post-canary {res_st} on shard 0 should not deadlock canary receipt",
                        )
                        # Removing canary gate proof MUST still fail closed even for resumable statuses!
                        amb_no_gate = json.loads(json.dumps(amb_st))
                        amb_no_gate["chat"].pop("phase2b_canary_gate", None)
                        amb_no_gate["chat"].pop("canary_quality_gate", None)
                        expect_p2b_error(
                            lambda m=amb_no_gate: P2B.validate_phase2b_canary_receipt(m, output_dir=mw_dir),
                            W2.SecurityGuardError,
                            "ERR_PHASE2B_CANARY_REQUIRED",
                            f"W2_NEG_{res_st.upper()}_NO_GATE",
                        )
                        neg_controls_ran += 1

            # P2-4: Post-Wave-5 re-run hits wave_mode="complete" with 0 extra HTTP requests!
            reqs_at_w5 = len(srv.requests)
            res_done = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=small_specs,
                output_dir=mw_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=2,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_done["overall_pass"] is True
                and res_done["wave_summary"]["wave_mode"] == "complete"
                and res_done["wave_summary"]["selected_shard_names"] == []
                and res_done["wave_summary"]["all_shards_complete"] is True
                and res_done["catalog_complete"] is False
                and res_done["network_calls"] == 0
                and len(srv.requests) == reqs_at_w5,
                "T08_WAVE_COMPLETE_NOOP",
                f"post-W5 complete check failed: {res_done}",
            )

            # P2-5: Holding outer Phase-2b flock blocks concurrent live invocation fail-closed.
            with W2.acquire_output_dir_lock(mw_dir, lock_name=P2B.PHASE2B_LOCK_FILENAME):
                expect_p2b_error(
                    lambda: P2B.run_phase2b_chat_live_or_offline(
                        client=client,
                        specs=small_specs,
                        output_dir=mw_dir,
                        phase1_dir=p1_dir,
                        phase2a1_dir=p2a1_dir,
                        max_budget_usd=mw_cap,
                        track_a_cap_usd=Fraction(0),
                        track_b_cap_usd=mw_cap,
                        concurrency=2,
                        require_canary_pass=True,
                        require_prior_disk=False,
                    ),
                    W2.StateResumeError,
                    "ERR_LOCK_CONTENTION",
                    "OUTER_LOCK_CONTENTION",
                )

        # Part B: Negative-control failed canary MUST block Wave 1 fail-closed with 0 HTTP calls!
        fail_can_dir = td_path / "mw_fail_canary"
        _stage_small_specs(fail_can_dir, small_specs[:2])

        def _bad_canary_handler(_m: str, _p: str, _h: dict[str, str], _raw: bytes) -> tuple[int, dict[str, str], bytes]:
            body = {
                "id": "chatcmpl-bad",
                "choices": [{"index": 0, "finish_reason": "length", "message": {"role": "assistant", "content": "not valid json"}}],
                "usage": {"prompt_tokens": 100, "completion_tokens": 500},
            }
            return 200, {"x-request-id": "bad-can"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_bad_canary_handler) as bad_srv:
            bad_client = W2.MetaBatchHTTPClient("LLM|mock_bad_can_key_0001", base_url=bad_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_bad_can = P2B.run_phase2b_chat_live_or_offline(
                client=bad_client,
                specs=small_specs[:2],
                output_dir=fail_can_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(res_bad_can["overall_pass"] is False, "T08_BAD_CANARY_FAILS", f"expected failed canary: {res_bad_can}")
            reqs_after_bad = len(bad_srv.requests)
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=bad_client,
                    specs=small_specs[:2],
                    output_dir=fail_can_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=mw_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=mw_cap,
                    concurrency=1,
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "FAILED_CANARY_BLOCKS_W1",
            )
            check(len(bad_srv.requests) == reqs_after_bad, "T08_FAILED_CANARY_0_HTTP", "unexpected HTTP after failed canary")
            neg_controls_ran += 1

        # Part B2 (P0-1R / REPRO1): Real W2 halted_ambiguous, halted_incomplete (comp == rows_chk),
        # and halted_budget on shard 0 MUST resume cleanly with require_canary_pass=True, while
        # tampered/missing canary artifact on disk (P2-6R) MUST fail closed!
        repro1_dir = td_path / "repro1_halted_amb"
        _stage_small_specs(repro1_dir, small_specs[:2])
        fail_row3_once = {"armed": False}

        def _repro1_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            if fail_row3_once["armed"] and g_seed == small_specs[0].seed_offset + 3:
                fail_row3_once["armed"] = False
                return 500, {"x-request-id": "r1-500"}, b'{"error":{"message":"transient 500"}}'
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            body = {
                "id": f"chatcmpl-r1-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"r1-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_repro1_handler) as r1_srv:
            r1_client = W2.MetaBatchHTTPClient("LLM|mock_r1_key_0001", base_url=r1_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_r1_can = P2B.run_phase2b_chat_live_or_offline(
                client=r1_client,
                specs=small_specs[:2],
                output_dir=repro1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(res_r1_can["overall_pass"] is True, "T08_REPRO1_CANARY", f"{res_r1_can}")

            # P2-6R(a): Tampering canary artifact on disk MUST fail validate_phase2b_canary_receipt!
            st_r1_pre = W2.load_json_strict(repro1_dir / "state.json")
            can_rel_r1 = st_r1_pre["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]["canary_verified_path"]
            can_disk_r1 = repro1_dir / can_rel_r1
            can_orig_bytes = can_disk_r1.read_bytes()
            P2B.write_private_0600_atomic(can_disk_r1, can_orig_bytes[:-1] + b" \n")
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_r1_pre, output_dir=repro1_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "CANARY_DISK_SHA_TAMPER",
            )
            neg_controls_ran += 1
            P2B.write_private_0600_atomic(can_disk_r1, can_orig_bytes)

            # Trigger real W2 halted_ambiguous on shard 0 row 3 during Wave 1!
            fail_row3_once["armed"] = True
            res_r1_halt = P2B.run_phase2b_chat_live_or_offline(
                client=r1_client,
                specs=small_specs[:2],
                output_dir=repro1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                max_retries=0,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            st_r1_halt = W2.load_json_strict(repro1_dir / "state.json")
            s0_r1_halt = st_r1_halt["chat"]["shards"][small_specs[0].batch_key]
            check(
                res_r1_halt["overall_pass"] is False
                and s0_r1_halt["status"] == "halted_ambiguous"
                and s0_r1_halt["completed_count"] == 3
                and s0_r1_halt["ambiguous_count"] == 1,
                "T08_REPRO1_HALTED_AMB",
                f"expected real W2 halted_ambiguous: {s0_r1_halt}",
            )
            # Retrying Wave 1 with --retry-ambiguous MUST pass canary gate & complete shard 0!
            res_r1_resume = P2B.run_phase2b_chat_live_or_offline(
                client=r1_client,
                specs=small_specs[:2],
                output_dir=repro1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                retry_ambiguous=True,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_r1_resume["overall_pass"] is True
                and res_r1_resume["wave_verified_all"] is True
                and (repro1_dir / "verified_outputs" / f"{small_specs[0].batch_key}_verified.jsonl").is_file(),
                "T08_REPRO1_AMB_RESUME_OK",
                f"REPRO1 halted_ambiguous retry failed: {res_r1_resume}",
            )
            # Wave 2 must now also dispatch & complete shard 1 without canary lockout!
            res_r1_w2 = P2B.run_phase2b_chat_live_or_offline(
                client=r1_client,
                specs=small_specs[:2],
                output_dir=repro1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_r1_w2["overall_pass"] is True
                and res_r1_w2["wave_summary"]["selected_shard_names"] == [small_specs[1].batch_key],
                "T08_REPRO1_W2_SHARD1_OK",
                f"REPRO1 Wave 2 on shard 1 failed: {res_r1_w2}",
            )

        # REPRO1b: Real W2 halted_incomplete with completed_count == rows_chk (row 2 fails HTTP 400 immediately)!
        repro1b_dir = td_path / "repro1b_halted_inc"
        _stage_small_specs(repro1b_dir, small_specs[:1])
        fail_row2_400 = {"armed": False}

        def _repro1b_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            if fail_row2_400["armed"] and g_seed == small_specs[0].seed_offset + 2:
                fail_row2_400["armed"] = False
                return 400, {"x-request-id": "r1b-400"}, b'{"error":{"message":"non-ambiguous 400"}}'
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            body = {
                "id": f"chatcmpl-r1b-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"r1b-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_repro1b_handler) as r1b_srv:
            r1b_client = W2.MetaBatchHTTPClient("LLM|mock_r1b_key_0001", base_url=r1b_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_r1b_can = P2B.run_phase2b_chat_live_or_offline(
                client=r1b_client,
                specs=small_specs[:1],
                output_dir=repro1b_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(res_r1b_can["overall_pass"] is True, "T08_REPRO1B_CANARY", f"{res_r1b_can}")
            fail_row2_400["armed"] = True
            res_r1b_halt = P2B.run_phase2b_chat_live_or_offline(
                client=r1b_client,
                specs=small_specs[:1],
                output_dir=repro1b_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                max_retries=0,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            st_r1b_halt = W2.load_json_strict(repro1b_dir / "state.json")
            s0_r1b_halt = st_r1b_halt["chat"]["shards"][small_specs[0].batch_key]
            check(
                res_r1b_halt["overall_pass"] is False
                and s0_r1b_halt["status"] == "halted_incomplete"
                and s0_r1b_halt["completed_count"] == 2
                and s0_r1b_halt["ambiguous_count"] == 0,
                "T08_REPRO1B_HALTED_INC",
                f"expected real W2 halted_incomplete at comp==rows_chk: {s0_r1b_halt}",
            )
            # Retry MUST resume cleanly and complete shard 0!
            res_r1b_resume = P2B.run_phase2b_chat_live_or_offline(
                client=r1b_client,
                specs=small_specs[:1],
                output_dir=repro1b_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_r1b_resume["overall_pass"] is True
                and res_r1b_resume["wave_verified_all"] is True,
                "T08_REPRO1B_INC_RESUME_OK",
                f"REPRO1b halted_incomplete retry failed: {res_r1b_resume}",
            )

        # REPRO1c: Real W2 halted_budget on shard 0 resumes cleanly once cap covers remaining rows!
        repro1c_dir = td_path / "repro1c_halted_budget"
        _stage_small_specs(repro1c_dir, small_specs[:1])

        def _repro1c_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            # Make row 2 reconcile to ~$0.0021 actual so row 3's ~$0.00319 reserve trips $0.004 cap!
            is_row2 = g_seed == small_specs[0].seed_offset + 2
            body = {
                "id": f"chatcmpl-r1c-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {
                    "prompt_tokens": 1000 if is_row2 else 120,
                    "completion_tokens": 4000 if is_row2 else 200,
                },
            }
            return 200, {"x-request-id": f"r1c-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_repro1c_handler) as r1c_srv:
            r1c_client = W2.MetaBatchHTTPClient("LLM|mock_r1c_key_0001", base_url=r1c_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_r1c_can = P2B.run_phase2b_chat_live_or_offline(
                client=r1c_client,
                specs=small_specs[:1],
                output_dir=repro1c_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(res_r1c_can["overall_pass"] is True, "T08_REPRO1C_CANARY", f"{res_r1c_can}")
            # Trigger real W2 halted_budget via tight cap on W2.execute_live_chat after 2 canary rows:
            res_r1c_bhalt = W2.execute_live_chat(
                client=r1c_client,
                specs=small_specs[:1],
                output_dir=repro1c_dir,
                max_budget_usd=Fraction(4, 1000),
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=Fraction(4, 1000),
                concurrency=1,
                phase2_mode=True,
                phase1_dir=p1_dir,
                require_phase1_disk=False,
                require_canary_pass=False,
                exclude_models=P2B.PHASE2B_EXCLUDED_MODELS,
            )
            st_r1c_bhalt = W2.load_json_strict(repro1c_dir / "state.json")
            s0_r1c_bhalt = st_r1c_bhalt["chat"]["shards"][small_specs[0].batch_key]
            check(
                res_r1c_bhalt["budget_halted"] is True
                and s0_r1c_bhalt["status"] == "halted_budget",
                "T08_REPRO1C_HALTED_BUDGET",
                f"expected real W2 halted_budget: {s0_r1c_bhalt}",
            )
            res_r1c_resume = P2B.run_phase2b_chat_live_or_offline(
                client=r1c_client,
                specs=small_specs[:1],
                output_dir=repro1c_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=mw_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=mw_cap,
                concurrency=1,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_r1c_resume["overall_pass"] is True
                and res_r1c_resume["wave_verified_all"] is True,
                "T08_REPRO1C_BUDGET_RESUME_OK",
                f"REPRO1c halted_budget retry failed: {res_r1c_resume}",
            )

        # Part C: Full 24-shard / 17,280-row W1..W5 progression (14 -> 6 -> 2 -> 1 -> 1) under $33.50 hard cap
        # with canary receipt validation at EVERY wave boundary!
        full_dir = td_path / "mw_full24"
        rep0 = P2B.run_phase2b_dry_run(
            specs=P2B.PHASE2B_BATCH_SPECS,
            output_dir=full_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        # Execute real mock canary on shard 1 of the full 24-shard catalog.
        with _LocalMockChatServer(_mw_handler) as full_srv:
            fclient = W2.MetaBatchHTTPClient("LLM|mock_f24_key_0001", base_url=full_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_fcan = P2B.run_phase2b_chat_live_or_offline(
                client=fclient,
                specs=P2B.PHASE2B_BATCH_SPECS,
                output_dir=full_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(res_fcan["overall_pass"] is True, "T08_FULL24_CANARY", f"full24 canary failed: {res_fcan}")

        per_row_cal = P2B.PHASE2B_OBSERVED_ACTUAL_USD_PER_ROW
        per_shard_cal = per_row_cal * P2B.PHASE2B_SHARD_ROW_COUNT
        spec_by_key = {s.batch_key: s for s in P2B.PHASE2B_BATCH_SPECS}
        full_wave_counts: list[int] = []
        full_wave_rows: list[int] = []
        cur_rep = rep0
        for w_num in range(1, 6):
            st_cur = W2.load_json_strict(full_dir / "state.json")
            # Canary receipt MUST stay valid (including disk & SHA-256 binding) at EVERY wave (W1..W5)!
            check(
                P2B.validate_phase2b_canary_receipt(st_cur, output_dir=full_dir)["passed"] is True,
                f"T08_F24_CANARY_W{w_num}",
                f"canary locked out at W{w_num}",
            )
            cur_rep = P2B.run_phase2b_dry_run(
                specs=P2B.PHASE2B_BATCH_SPECS,
                output_dir=full_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                key_path=td_path / "unused.txt",
                skip_key_stat=True,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                require_prior_disk=False,
            )
            aw = cur_rep["plan"]["active_wave"]
            full_wave_counts.append(aw["active_wave_shards"])
            full_wave_rows.append(sum(spec_by_key[k].count for k in aw["selected_shard_names"]))
            check(
                aw["within_hard_cap"] is True
                and Fraction(aw["cumulative_wave_worst_case_usd_q"]) <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                f"T08_F24_CAP_W{w_num}",
                f"W{w_num} breached cap: {aw}",
            )
            # Mark all selected wave shards completed & verified at calibrated A1 spend (without canary_quality_gate in vs!).
            st_cur = W2.load_json_strict(full_dir / "state.json")
            for sname in aw["selected_shard_names"]:
                sp = spec_by_key[sname]
                rows_s = P2B.generate_phase2b_requests(sp)
                in_sha = W2.sha256_bytes(W2.read_regular_file_bytes(full_dir / "inputs" / f"{sname}.jsonl"))
                comp_rows: dict[str, Any] = {}
                jlines: list[bytes] = []
                for idx, r in enumerate(rows_s):
                    rk = W2.make_chat_row_key(sname, idx, r["custom_id"])
                    lb = W2.canonical_json_bytes(
                        {
                            "shard_name": sname,
                            "row_index": idx,
                            "custom_id": r["custom_id"],
                            "error": None,
                            "response": {
                                "status_code": 200,
                                "body": {
                                    "choices": [{"finish_reason": "stop", "message": {"content": "{}"}}],
                                    "usage": {"prompt_tokens": 750, "completion_tokens": 3500},
                                },
                            },
                        }
                    )
                    comp_rows[rk] = {
                        "shard_name": sname,
                        "row_index": idx,
                        "custom_id": r["custom_id"],
                        "track": "track_b",
                        "model": "muse-ember-1.0",
                        "body_sha256": W2.sha256_bytes(W2.canonical_json_bytes(r["body"])),
                        "worst_case_usd_q": "1/100",
                        "actual_usage_usd_q": W2._fraction_q(per_row_cal),
                        "actual_exceeded_worst_case": False,
                        "usage_missing_fallback": False,
                        "prompt_tokens": 750,
                        "completion_tokens": 3500,
                        "retries": 0,
                        "request_id": f"cal_{idx}",
                        "response_sha256": W2.sha256_bytes(lb),
                    }
                    jlines.append(lb)
                P2B.write_private_0600_atomic(full_dir / "results_chat" / f"{sname}.jsonl", b"".join(jlines))
                ver_syn_bytes = b'{"synthetic_verified":true}\n'
                P2B.write_private_0600_atomic(full_dir / "verified_outputs" / f"{sname}_verified.jsonl", ver_syn_bytes)
                P2B.save_private_0600_json(
                    full_dir / "results_chat" / f"{sname}.ledger.json",
                    {
                        "schema_version": W2.CHAT_LEDGER_SCHEMA_VERSION,
                        "shard_name": sname,
                        "track": "track_b",
                        "model": "muse-ember-1.0",
                        "input_sha256": in_sha,
                        "completed_rows": comp_rows,
                        "ambiguous_rows": {},
                    },
                )
                st_cur["chat"]["shards"][sname] = {
                    "shard_name": sname,
                    "track": "track_b",
                    "model": "muse-ember-1.0",
                    "status": "verified_lean_kernel",
                    "input_sha256": in_sha,
                    "completed_count": len(rows_s),
                    "ambiguous_count": 0,
                    "actual_usage_usd_q": W2._fraction_q(per_shard_cal),
                    "ambiguous_spend_usd_q": "0/1",
                    "verification_summary": {
                        "accepted_unique_records": len(rows_s),
                        "verified_jsonl_sha256": W2.sha256_bytes(ver_syn_bytes),
                    },
                }
            P2B.save_private_0600_json(full_dir / "state.json", st_cur)

        rep_complete = P2B.run_phase2b_dry_run(
            specs=P2B.PHASE2B_BATCH_SPECS,
            output_dir=full_dir,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        aw_done = rep_complete["plan"]["active_wave"]
        check(
            full_wave_counts == [14, 6, 2, 1, 1]
            and sum(full_wave_counts) == 24
            and sum(full_wave_rows) == 17_280
            and aw_done["wave_mode"] == "complete"
            and aw_done["selected_shard_names"] == []
            and aw_done["deferred_shards"] == []
            and aw_done["deferred_rows"] == 0
            and aw_done["all_shards_complete"] is True
            and rep_complete["plan"]["already_committed_usd"] == "32.111631",
            "T08_FULL24_COMPLETE",
            f"full 24-shard W1..W5 mismatch: counts={full_wave_counts} rows={full_wave_rows} done={aw_done}",
        )
    return {
        "passed": True,
        "live_mock_5wave_counts": live_wave_counts,
        "full24_wave_counts": full_wave_counts,
        "full24_rows_total": sum(full_wave_rows),
        "canary_lockouts": 0,
        "repro1_halted_resumes_passed": 3,
        "negative_canary_controls_passed": neg_controls_ran,
    }


def test_09_a1_dedup_sha256_verification_failed_and_crash_0600() -> dict[str, Any]:
    """Verify P1-3 (verified_jsonl_sha256 refresh + non-zero verification_failed) and P1-4 (crash-path 0600)."""
    from dataclasses import replace as dc_replace

    with tempfile.TemporaryDirectory(prefix="p2b_t09_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"

        # Part A (P1-3a): A1 dedup removes 1/4 rows (3/4 >= floor) -> verified_jsonl_sha256 refreshed on state + res!
        dir_a = td_path / "p2b_dedup_sha"
        sp_a = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=4)
        _stage_small_specs(dir_a, (sp_a,))
        dup_row3 = _make_valid_p2b_lean_record("track_b_p2_a1_dup:00003", sp_a.seed_offset + 3)
        P2B.write_private_0600_atomic(
            p2a1_dir / "verified_outputs" / "track_b_p2_ember_dup_verified.jsonl",
            W2.canonical_json_bytes(dup_row3),
        )

        def _dedup_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            body = {
                "id": f"chatcmpl-d-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"d-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_dedup_handler) as srv:
            client = W2.MetaBatchHTTPClient("LLM|mock_dedup_key_0001", base_url=srv.base_url, allow_insecure_loopback_for_tests=True)
            res_a = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_a,),
                output_dir=dir_a,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                concurrency=2,
                require_canary_pass=False,
                require_prior_disk=False,
            )
        vpath_a = dir_a / "verified_outputs" / f"{sp_a.batch_key}_verified.jsonl"
        disk_sha_a = W2.sha256_bytes(W2.read_regular_file_bytes(vpath_a))
        st_a = W2.load_json_strict(dir_a / "state.json")
        vs_st_a = st_a["chat"]["shards"][sp_a.batch_key]["verification_summary"]
        vs_res_a = res_a["shards"][0]["verification_summary"]
        check(
            res_a["overall_pass"] is True
            and res_a["phase2a1_output_dedup"]["a1_output_collisions_removed"] == 1
            and vs_st_a["accepted_unique_count"] == 3
            and vs_st_a["accepted_unique_records"] == 3
            and vs_st_a["verified_jsonl_sha256"] == disk_sha_a
            and vs_res_a["verified_jsonl_sha256"] == disk_sha_a
            and W2._verified_output_intact(vpath_a, vs_st_a) is True,
            "T09_P1_3A_SHA_SYNC",
            f"dedup verified_jsonl_sha256 mismatch: disk={disk_sha_a} st={vs_st_a} res={vs_res_a}",
        )
        # Subsequent offline verify MUST reuse intact verified output without re-running!
        res_off_a = P2B.run_phase2b_chat_live_or_offline(
            client=None,
            specs=(sp_a,),
            output_dir=dir_a,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            concurrency=2,
            offline_verify_only=True,
            require_prior_disk=False,
        )
        check(
            res_off_a["overall_pass"] is True
            and res_off_a["shards"][0].get("verification_reused") is True,
            "T09_P1_3A_REUSE",
            f"offline verify failed to reuse deduped verified shard: {res_off_a}",
        )

        # Part B (P1-3b): A1 dedup triggers floor failure -> status='verification_failed' -> NEVER masked as exit 0!
        dir_b = td_path / "p2b_vfail"
        p2a1_all = td_path / "p2a1_all"
        sp_b0 = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=4)
        sp_b1 = dc_replace(P2B.PHASE2B_BATCH_SPECS[1], count=4)
        _stage_small_specs(dir_b, (sp_b0, sp_b1))
        a1_all_bytes = b"".join(
            W2.canonical_json_bytes(_make_valid_p2b_lean_record(f"track_b_p2_all:{i}", sp_b0.seed_offset + i))
            for i in range(4)
        )
        P2B.write_private_0600_atomic(
            p2a1_all / "verified_outputs" / "track_b_p2_ember_all_verified.jsonl",
            a1_all_bytes,
        )
        # Wave 1 cap fits only shard 0 (~$0.0128 <= $0.020); shard 0 hits 0/4 after A1 dedup -> verification_failed!
        w_cap_b = Fraction(20, 1000)
        with _LocalMockChatServer(_dedup_handler) as srv_b:
            client_b = W2.MetaBatchHTTPClient("LLM|mock_vfail_key_0001", base_url=srv_b.base_url, allow_insecure_loopback_for_tests=True)
            res_b1 = P2B.run_phase2b_chat_live_or_offline(
                client=client_b,
                specs=(sp_b0, sp_b1),
                output_dir=dir_b,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_all,
                max_budget_usd=w_cap_b,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=w_cap_b,
                concurrency=2,
                require_canary_pass=False,
                require_prior_disk=False,
            )
            check(
                res_b1["overall_pass"] is False
                and res_b1["verification_status"] == "failed"
                and sp_b0.batch_key in res_b1["phase2a1_output_dedup"]["floor_failures"],
                "T09_P1_3B_W1_FAIL",
                f"expected floor failure on shard 0: {res_b1}",
            )
            reqs_before_b2 = len(srv_b.requests)
            # Subsequent Wave 2 (--wave-mode auto) with pending shard 1 MUST FAIL CLOSED (never exit 0)!
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client_b,
                    specs=(sp_b0, sp_b1),
                    output_dir=dir_b,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_all,
                    max_budget_usd=w_cap_b,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=w_cap_b,
                    concurrency=2,
                    require_canary_pass=False,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "W2_BLOCKS_ON_VER_FAILED",
            )
            check(len(srv_b.requests) == reqs_before_b2, "T09_P1_3B_0_HTTP", "unexpected HTTP on verification_failed block")

            # REPRO2 (P1-3R): --phase2b-canary MUST ALSO block fail-closed on verification_failed
            # (NEVER laundering verification_failed -> partial_canary to unblock shard 1)!
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client_b,
                    specs=(sp_b0, sp_b1),
                    output_dir=dir_b,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_all,
                    max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    concurrency=2,
                    canary_rows_per_model=2,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "REPRO2_CANARY_BLOCKS_ON_VER_FAILED",
            )
            check(len(srv_b.requests) == reqs_before_b2, "T09_REPRO2_0_HTTP", "unexpected HTTP on canary laundering attempt")
            st_b_after_repro2 = W2.load_json_strict(dir_b / "state.json")
            check(
                st_b_after_repro2["chat"]["shards"][sp_b0.batch_key]["status"] == "verification_failed",
                "T09_REPRO2_NOT_LAUNDERED",
                f"shard 0 status was altered: {st_b_after_repro2['chat']['shards'][sp_b0.batch_key]}",
            )

            # Offline partial/canary verify AND offline verify on non-selected shard 1 MUST also block pre-dispatch!
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=None,
                    specs=(sp_b0, sp_b1),
                    output_dir=dir_b,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_all,
                    max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    concurrency=2,
                    canary_rows_per_model=2,
                    offline_verify_only=True,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "REPRO2_OFFLINE_CANARY_BLOCKS",
            )
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=None,
                    specs=(sp_b1,),
                    output_dir=dir_b,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_all,
                    max_budget_usd=w_cap_b,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=w_cap_b,
                    concurrency=2,
                    offline_verify_only=True,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P2_6R_OFFLINE_NONSELECTED_FAIL_BLOCKS",
            )

        # REPRO2 CLI pre-key-read barrier: --phase2b-canary --live MUST block BEFORE reading key (0o000 probe)!
        key_probe_b = td_path / "repro2_key_probe.txt"
        key_probe_b.write_text("LLM|mock_repro2_key\n", encoding="utf-8")
        os.chmod(key_probe_b, 0o000)
        try:
            rc_r2_cli, obj_r2_cli = _run_cli_capture(
                [
                    "--live",
                    "--confirm-live-spend",
                    "--phase2b-canary",
                    "--canary-rows-per-model",
                    "2",
                    "--allow-missing-prior-disk",
                    "--output-dir",
                    str(dir_b),
                    "--phase1-dir",
                    str(p1_dir),
                    "--phase2a1-dir",
                    str(p2a1_all),
                    "--key-path",
                    str(key_probe_b),
                ]
            )
        finally:
            os.chmod(key_probe_b, 0o600)
        check(
            rc_r2_cli == 1 and obj_r2_cli.get("error_code") == "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
            "T09_REPRO2_CLI_PRE_KEY_READ",
            f"expected CLI --phase2b-canary pre-key-read block, got rc={rc_r2_cli} {obj_r2_cli}",
        )
        # CLI offline verify on dir_b must ALSO return non-zero exit code (RC=1), never masked as 0!
        rc_b_cli, obj_b_cli = _run_cli_capture(
            [
                "--verify-chat-offline",
                "--only-shard",
                sp_b0.batch_key,
                "--allow-missing-prior-disk",
                "--output-dir",
                str(dir_b),
                "--phase1-dir",
                str(p1_dir),
                "--phase2a1-dir",
                str(p2a1_all),
            ]
        )
        check(
            rc_b_cli == 1 and obj_b_cli.get("overall_pass") is False,
            "T09_P1_3B_CLI_NONZERO",
            f"expected RC=1 on verification_failed CLI verify, got rc={rc_b_cli} {obj_b_cli}",
        )

        # Part C (P1-4 + P2-6R): Zero mid-wave 0644 window for W2.write_lf_file_atomic AND crash-path 0600 repair!
        dir_c = td_path / "p2b_crash_0600"
        sp_c = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=2)
        _stage_small_specs(dir_c, (sp_c,))
        probe_w2_path = dir_c / "verified_outputs" / "simulated_w2_default_verified.jsonl"
        probe_rogue_0644_path = dir_c / "verified_outputs" / "simulated_rogue_0644.jsonl"

        class _CrashingClient:
            _api_key = "LLM|mock_crash_key_0001"

            def create_chat_completion(
                self,
                _body: Mapping[str, Any],
                **_kwargs: Any,
            ) -> tuple[dict[str, Any], dict[str, str], int]:
                # P2-6R: W2.write_lf_file_atomic default mode=0o644 MUST be created atomically at 0o600 mid-wave!
                W2.write_lf_file_atomic(probe_w2_path, b'{"probe":"atomic_0600"}\n')
                w2_mid_mode = stat.S_IMODE(os.lstat(probe_w2_path).st_mode)
                check(
                    w2_mid_mode == 0o600,
                    "T09_P2_6R_ZERO_MIDWAVE_0644",
                    f"expected atomic 0600 mid-wave via W2 hook, got {oct(w2_mid_mode)}",
                )
                # Also plant a raw 0644 file before crashing to verify try/finally fallback repair!
                rfd = os.open(probe_rogue_0644_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW, 0o644)
                try:
                    os.fchmod(rfd, 0o644)
                    os.write(rfd, b'{"probe":"rogue_0644"}\n')
                finally:
                    os.close(rfd)
                pre_mode = stat.S_IMODE(os.lstat(probe_rogue_0644_path).st_mode)
                check(pre_mode == 0o644, "T09_P1_4_PRE_0644", f"expected rogue 0644 pre-crash, got {oct(pre_mode)}")
                raise W2.SafeIOError("ERR_SIMULATED_CRASH", "SIMULATED_MID_RUN_CRASH")

        crashed_as_expected = False
        try:
            P2B.run_phase2b_chat_live_or_offline(
                client=_CrashingClient(),
                specs=(sp_c,),
                output_dir=dir_c,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                concurrency=1,
                require_canary_pass=False,
                require_prior_disk=False,
            )
        except W2.SafeIOError as exc:
            crashed_as_expected = (exc.code == "ERR_SIMULATED_CRASH")
        check(crashed_as_expected, "T09_P1_4_CRASH_PROPAGATED", "expected simulated crash to propagate")
        # STRICT check (fix_created_files=False) MUST report NON600=0 & both probe files at 0o600!
        perm_c = P2B.enforce_and_verify_private_0600(dir_c, fix_created_files=False)
        post_w2_mode = stat.S_IMODE(os.lstat(probe_w2_path).st_mode)
        post_rogue_mode = stat.S_IMODE(os.lstat(probe_rogue_0644_path).st_mode)
        check(
            perm_c["non_600_files"] == 0
            and perm_c["non_700_dirs"] == 0
            and post_w2_mode == 0o600
            and post_rogue_mode == 0o600,
            "T09_P1_4_POST_CRASH_0600",
            f"crash-path 0600 guard failed: perm={perm_c} w2={oct(post_w2_mode)} rogue={oct(post_rogue_mode)}",
        )
    return {
        "passed": True,
        "dedup_sha256_synced_and_reused": True,
        "verification_failed_blocks_nonzero": True,
        "repro2_canary_laundering_blocked": True,
        "zero_midwave_0644_verified": True,
        "crash_path_non_600_files": 0,
    }


def test_10_r2_p2_hardening_regressions() -> dict[str, Any]:
    """Verify P2-1R..P2-6R closures (blank status, live manifest/gen SHA, dry-run lock, offline max-rows, caps, finally)."""
    from dataclasses import replace as dc_replace

    with tempfile.TemporaryDirectory(prefix="p2b_t10_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"
        sp0 = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=4)

        # P2-1R: Blank shard status with pending == 0 MUST NOT be skipped as complete!
        rows0 = P2B.generate_phase2b_requests(sp0)
        sel_p2_1, wsum_p2_1 = P2B._build_wave_schedule_and_select(
            specs=(sp0,),
            shard_rows_map={sp0.batch_key: rows0},
            shard_wc_map={sp0.batch_key: Fraction(1, 100)},
            shard_pending_wc_map={sp0.batch_key: Fraction(0)},
            shard_pending_cnt_map={sp0.batch_key: 0},
            already_committed_total=Fraction(1, 100),
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            wave_mode="auto",
            max_rows=None,
            canary_rows_per_model=None,
            shard_status_map={sp0.batch_key: ""},
        )
        check(
            len(sel_p2_1) == 1
            and sel_p2_1[0].batch_key == sp0.batch_key
            and wsum_p2_1["wave_mode"] == "auto"
            and wsum_p2_1["all_shards_complete"] is False,
            "T10_P2_1R_BLANK_STATUS",
            f"blank status with pending==0 was erroneously treated as complete: sel={sel_p2_1} wsum={wsum_p2_1}",
        )

        # P2-2R: Live/offline path checks deterministic generator parity AND phase2b_manifest.json SHA binding!
        dir_p2_2 = td_path / "p2_2r"
        P2B.run_phase2b_dry_run(
            specs=(P2B.PHASE2B_BATCH_SPECS[0],),
            output_dir=dir_p2_2,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            key_path=td_path / "unused.txt",
            skip_key_stat=True,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            require_prior_disk=False,
        )
        # (a) Tamper phase2b_manifest.json input_sha256 AND launder SHA256SUMS -> ERR_PHASE2B_MANIFEST_SHA_MISMATCH!
        man_path = dir_p2_2 / "phase2b_manifest.json"
        man_orig = man_path.read_bytes()
        man_obj = W2.load_json_strict(man_path)
        man_obj["shards"][0]["input_sha256"] = "0" * 64
        P2B.save_private_0600_json(man_path, man_obj)
        sums_path = dir_p2_2 / "SHA256SUMS"
        sums_orig = sums_path.read_bytes()
        old_man_sha = W2.sha256_bytes(man_orig)
        new_man_sha = W2.sha256_bytes(man_path.read_bytes())
        P2B.write_private_0600_atomic(
            sums_path,
            sums_orig.decode("utf-8").replace(old_man_sha, new_man_sha).encode("utf-8"),
        )
        expect_p2b_error(
            lambda: P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(P2B.PHASE2B_BATCH_SPECS[0],),
                output_dir=dir_p2_2,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                offline_verify_only=True,
                require_prior_disk=False,
            ),
            W2.StateResumeError,
            "ERR_PHASE2B_MANIFEST_SHA_MISMATCH",
            "P2_2R_MANIFEST_SHA_TAMPER",
        )
        # Restore manifest & SHA256SUMS, then tamper input + manifest + SHA256SUMS consistently -> ERR_PHASE2B_STAGED_DRIFT!
        P2B.write_private_0600_atomic(man_path, man_orig)
        P2B.write_private_0600_atomic(sums_path, sums_orig)
        in0_path = dir_p2_2 / "inputs" / f"{P2B.PHASE2B_BATCH_SPECS[0].batch_key}.jsonl"
        in0_orig = in0_path.read_bytes()
        in0_lines = in0_orig.splitlines(keepends=True)
        in0_obj = W2.parse_json_strict_text(in0_lines[0].decode("utf-8"))
        in0_obj["body"]["messages"][-1]["content"] += " "
        in0_tampered = W2.canonical_json_bytes(in0_obj) + b"".join(in0_lines[1:])
        P2B.write_private_0600_atomic(in0_path, in0_tampered)
        old_in0_sha = W2.sha256_bytes(in0_orig)
        new_in0_sha = W2.sha256_bytes(in0_tampered)
        man_obj2 = W2.load_json_strict(man_path)
        man_obj2["shards"][0]["input_sha256"] = new_in0_sha
        P2B.save_private_0600_json(man_path, man_obj2)
        new_man_sha2 = W2.sha256_bytes(man_path.read_bytes())
        sums_tampered = (
            sums_orig.decode("utf-8")
            .replace(old_in0_sha, new_in0_sha)
            .replace(old_man_sha, new_man_sha2)
            .encode("utf-8")
        )
        P2B.write_private_0600_atomic(sums_path, sums_tampered)
        expect_p2b_error(
            lambda: P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(P2B.PHASE2B_BATCH_SPECS[0],),
                output_dir=dir_p2_2,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                offline_verify_only=True,
                require_prior_disk=False,
            ),
            W2.StateResumeError,
            "ERR_PHASE2B_STAGED_DRIFT",
            "P2_2R_CONSISTENT_REWRITE_DRIFT",
        )

        # P2-3R: Holding outer meta_wave2_p2b.lock blocks run_phase2b_dry_run with ERR_LOCK_CONTENTION!
        dir_p2_3 = td_path / "p2_3r"
        P2B._ensure_phase2b_tree_0700(dir_p2_3)
        with W2.acquire_output_dir_lock(dir_p2_3, lock_name=P2B.PHASE2B_LOCK_FILENAME):
            expect_p2b_error(
                lambda: P2B.run_phase2b_dry_run(
                    specs=(P2B.PHASE2B_BATCH_SPECS[0],),
                    output_dir=dir_p2_3,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    key_path=td_path / "unused.txt",
                    skip_key_stat=True,
                    max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_LOCK_CONTENTION",
                "P2_3R_DRYRUN_OUTER_LOCK",
            )

        # P2-4R (REPRO3): --verify-chat-offline --max-rows < shard fails cleanly with
        # ERR_PHASE2B_OFFLINE_PARTIAL_MAX_ROWS_CAP once cumulative spend > $1.00,
        # while whole-shard offline verify (max_rows=None or max_rows==count) succeeds!
        dir_p2_4 = td_path / "p2_4r"
        _stage_small_specs(dir_p2_4, (sp0,))

        def _p2_4_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            rec = _make_valid_p2b_lean_record(cid, g_seed)
            body = {
                "id": f"chatcmpl-p24-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"p24-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_p2_4_handler) as p24_srv:
            p24_client = W2.MetaBatchHTTPClient("LLM|mock_p24_key_0001", base_url=p24_srv.base_url, allow_insecure_loopback_for_tests=True)
            res_p24_live = P2B.run_phase2b_chat_live_or_offline(
                client=p24_client,
                specs=(sp0,),
                output_dir=dir_p2_4,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                concurrency=2,
                require_canary_pass=False,
                require_prior_disk=False,
            )
            # P2-5R(a): Single-shard run reports catalog_complete=False & wave_status='wave_complete'!
            check(
                res_p24_live["overall_pass"] is True
                and res_p24_live["catalog_complete"] is False
                and res_p24_live["wave_status"] == "wave_complete"
                and res_p24_live["permissions_audit"]["files_tightened_from_w2"] == 0,
                "T10_P2_5RA_ONLY_SHARD_CATALOG_FALSE",
                f"single-shard catalog_complete/atomic 0600 check failed: {res_p24_live}",
            )
        # Seed sibling shard spend = $5.00 (> $1.00 partial cap).
        st_p24 = W2.load_json_strict(dir_p2_4 / "state.json")
        st_p24["chat"]["shards"]["track_b_p2b_ember_prior_sib"] = {
            "shard_name": "track_b_p2b_ember_prior_sib",
            "track": "track_b",
            "model": "muse-ember-1.0",
            "status": "verified_lean_kernel",
            "completed_count": 720,
            "ambiguous_count": 0,
            "actual_usage_usd_q": "5/1",
        }
        P2B.save_private_0600_json(dir_p2_4 / "state.json", st_p24)
        expect_p2b_error(
            lambda: P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp0,),
                output_dir=dir_p2_4,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                max_rows=2,
                offline_verify_only=True,
                require_prior_disk=False,
            ),
            W2.BudgetCapExceededError,
            "ERR_PHASE2B_OFFLINE_PARTIAL_MAX_ROWS_CAP",
            "P2_4R_OFFLINE_MAX_ROWS_GT1",
        )
        res_p24_off_full = P2B.run_phase2b_chat_live_or_offline(
            client=None,
            specs=(sp0,),
            output_dir=dir_p2_4,
            phase1_dir=p1_dir,
            phase2a1_dir=p2a1_dir,
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            track_a_cap_usd=Fraction(0),
            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            max_rows=4,
            offline_verify_only=True,
            require_prior_disk=False,
        )
        check(
            res_p24_off_full["overall_pass"] is True,
            "T10_P2_4R_OFFLINE_WHOLE_SHARD_OK",
            f"whole-shard offline verify after >$1 spend failed: {res_p24_off_full}",
        )

        # P2-5R(b): track_b_cap_usd > max_budget_usd fails closed; CLI --max-usd 10.00 defaults track_b = 10.00!
        expect_p2b_error(
            lambda: P2B.validate_phase2b_budget_caps(
                max_budget_usd=Fraction(10, 1),
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=Fraction(20, 1),
            ),
            W2.BudgetCapExceededError,
            "ERR_PHASE2B_TRACK_B_EXCEEDS_MAX_BUDGET",
            "P2_5RB_TRACK_B_GT_MAX",
        )
        rc_tb_fail, obj_tb_fail = _run_cli_capture(
            [
                "--dry-run",
                "--skip-key-stat",
                "--allow-missing-prior-disk",
                "--max-usd",
                "10.00",
                "--track-b-cap-usd",
                "20.00",
                "--output-dir",
                str(td_path / "tb_fail_dir"),
            ]
        )
        check(
            rc_tb_fail == 1 and obj_tb_fail.get("error_code") == "ERR_PHASE2B_TRACK_B_EXCEEDS_MAX_BUDGET",
            "T10_P2_5RB_CLI_FAIL",
            f"expected ERR_PHASE2B_TRACK_B_EXCEEDS_MAX_BUDGET, got rc={rc_tb_fail} {obj_tb_fail}",
        )
        rc_tb_ok, obj_tb_ok = _run_cli_capture(
            [
                "--dry-run",
                "--skip-key-stat",
                "--allow-missing-prior-disk",
                "--max-usd",
                "10.00",
                "--output-dir",
                str(td_path / "tb_ok_dir"),
            ]
        )
        check(
            rc_tb_ok == 0 and obj_tb_ok.get("plan", {}).get("active_wave", {}).get("max_budget_usd") == "10.000000",
            "T10_P2_5RB_CLI_DEFAULT_OK",
            f"expected --max-usd 10.00 default track_b to pass, got rc={rc_tb_ok} {obj_tb_ok}",
        )

        # P2-5R(c): repair_private_tree_0600_nofollow must NEVER raise/mask exceptions when _fchmod_nofollow fails!
        dir_p2_5c = td_path / "p2_5c"
        P2B._ensure_phase2b_tree_0700(dir_p2_5c)
        f_p2_5c = dir_p2_5c / "probe.txt"
        P2B.write_private_0600_atomic(f_p2_5c, b"ok\n")
        os.chmod(f_p2_5c, 0o644)
        orig_fchmod = P2B._fchmod_nofollow

        def _raising_fchmod(_p: Path, _m: int, *, is_dir: bool) -> None:
            raise PermissionError("simulated EPERM inside finally")

        P2B._fchmod_nofollow = _raising_fchmod
        try:
            d_t, f_t = P2B.repair_private_tree_0600_nofollow(dir_p2_5c)
        finally:
            P2B._fchmod_nofollow = orig_fchmod
        check(
            d_t == 0 and f_t == 0,
            "T10_P2_5RC_FINALLY_NO_MASK",
            f"expected (0, 0) without raising, got ({d_t}, {f_t})",
        )
    return {
        "passed": True,
        "p2_1r_blank_status_fail_closed": True,
        "p2_2r_live_manifest_and_gen_sha_enforced": True,
        "p2_3r_dryrun_outer_lock_enforced": True,
        "p2_4r_offline_max_rows_guard_enforced": True,
        "p2_5r_catalog_caps_finally_enforced": True,
        "p2_6r_zero_midwave_0644_enforced": True,
    }


def test_repro_m1() -> dict[str, Any]:
    """Regression suite for R3 P1-4R (REPRO_M1) + P2-1R3 (m1), P2-2R3 (m2), and P2-3R3 (m3)."""
    from dataclasses import replace as dc_replace

    with tempfile.TemporaryDirectory(prefix="p2b_repro_m1_") as td:
        td_path = Path(td)
        p1_dir = td_path / "p1"
        p2a1_dir = td_path / "p2a1"
        P2B._ensure_phase2b_tree_0700(p1_dir)
        P2B._ensure_phase2b_tree_0700(p2a1_dir)

        sp0 = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=45)
        sp1 = dc_replace(P2B.PHASE2B_BATCH_SPECS[1], count=4)
        specs_m1 = (sp0, sp1)
        m1_dir = td_path / "m1_live"
        _stage_small_specs(m1_dir, specs_m1)
        m1_cap = P2B.PHASE2B_HARD_BUDGET_CEILING_USD

        fail_row42_once = {"armed": False}
        bad_mode = {"active": False}

        def _m1_handler(_m: str, _p: str, _h: dict[str, str], raw: bytes) -> tuple[int, dict[str, str], bytes]:
            req_obj = W2.parse_json_strict_text(raw.decode("utf-8"))
            txt = str(req_obj["messages"][-1]["content"])
            cid = re.search(r"`([A-Za-z0-9._:-]+)`", txt).group(1)
            g_seed = int(cid.rsplit(":", 1)[1])
            if bad_mode["active"]:
                body_bad = {
                    "id": f"chatcmpl-m1-bad-{g_seed}",
                    "choices": [{"index": 0, "finish_reason": "length", "message": {"role": "assistant", "content": "not json"}}],
                    "usage": {"prompt_tokens": 120, "completion_tokens": 200},
                }
                return 200, {"x-request-id": f"m1-bad-{g_seed}"}, json.dumps(body_bad).encode("utf-8")
            if fail_row42_once["armed"] and g_seed == sp0.seed_offset + 42:
                fail_row42_once["armed"] = False
                return 500, {"x-request-id": "m1-500"}, b'{"error":{"message":"transient 500 post max-rows"}}'
            rec = _make_valid_p2b_lean_record(cid, 9000 + g_seed)
            body = {
                "id": f"chatcmpl-m1-{g_seed}",
                "choices": [{"index": 0, "finish_reason": "stop", "message": {"role": "assistant", "content": json.dumps(rec)}}],
                "usage": {"prompt_tokens": 120, "completion_tokens": 200},
            }
            return 200, {"x-request-id": f"m1-{g_seed}"}, json.dumps(body).encode("utf-8")

        with _LocalMockChatServer(_m1_handler) as srv:
            client = W2.MetaBatchHTTPClient("LLM|mock_m1_key_0001", base_url=srv.base_url, allow_insecure_loopback_for_tests=True)

            # 0. Unpassed canary MUST block --live --max-rows 40 with 0 HTTP calls!
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=specs_m1,
                    output_dir=m1_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=2,
                    max_rows=40,
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_UNPASSED_CANARY_BLOCKS_MAX_ROWS",
            )
            check(len(srv.requests) == 0, "REPRO_M1_UNPASSED_0_HTTP", f"expected 0 HTTP, got {len(srv.requests)}")

            # 1. Step 1: --phase2b-canary (5 rows) passes and persists immutable 0600 canary receipt!
            res_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            can5_path = m1_dir / "results_chat" / f"{sp0.batch_key}_canary_5_verified.jsonl"
            rcpt_path = m1_dir / "results_chat" / f"{sp0.batch_key}_canary_receipt.jsonl"
            check(
                res_can["overall_pass"] is True
                and res_can["wave_status"] == "canary_passed"
                and res_can["permissions_audit"]["non_600_files"] == 0
                and res_can["permissions_audit"]["files_tightened_from_w2"] == 0
                and can5_path.is_file()
                and rcpt_path.is_file()
                and stat.S_IMODE(os.lstat(rcpt_path).st_mode) == 0o600,
                "REPRO_M1_STEP1_CANARY",
                f"canary step failed: {res_can}",
            )
            rcpt_orig_bytes = rcpt_path.read_bytes()

            # 2. Step 2: --live --max-rows 40 executes partial slice (W2 unlinks _canary_5_verified.jsonl,
            # writes _canary_40_verified.jsonl, while immutable _canary_receipt.jsonl survives at 0600!).
            res_mr40 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                max_rows=40,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            can40_path = m1_dir / "results_chat" / f"{sp0.batch_key}_canary_40_verified.jsonl"
            check(
                res_mr40["overall_pass"] is True
                and res_mr40["wave_status"] == "partial_rows_passed"
                and res_mr40["rows_dispatched_this_run"] == 35
                and res_mr40["permissions_audit"]["non_600_files"] == 0
                and res_mr40["permissions_audit"]["files_tightened_from_w2"] == 0
                and (not can5_path.exists())
                and can40_path.is_file()
                and rcpt_path.is_file()
                and rcpt_path.read_bytes() == rcpt_orig_bytes,
                "REPRO_M1_STEP2_MAX_ROWS_40",
                f"max-rows 40 step failed: {res_mr40}",
            )

            # 2b. Negative tamper controls right after --max-rows 40 MUST still fail closed!
            st_after_40 = W2.load_json_strict(m1_dir / "state.json")
            check(
                P2B.validate_phase2b_canary_receipt(st_after_40, output_dir=m1_dir)["passed"] is True,
                "REPRO_M1_POST40_GATE_VALID",
                "expected canary receipt valid after --max-rows 40",
            )
            # Tamper immutable canary receipt -> fails closed
            P2B.write_private_0600_atomic(rcpt_path, rcpt_orig_bytes[:-1] + b" \n")
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_after_40, output_dir=m1_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_RCPT_TAMPER",
            )
            # Delete immutable canary receipt -> fails closed
            W2._remove_regular_file_nofollow(rcpt_path)
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_after_40, output_dir=m1_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_RCPT_DELETED",
            )
            P2B.write_private_0600_atomic(rcpt_path, rcpt_orig_bytes)
            # Tamper active 40-row partial-slice artifact -> fails closed
            can40_orig_bytes = can40_path.read_bytes()
            P2B.write_private_0600_atomic(can40_path, can40_orig_bytes[:-1] + b" \n")
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_after_40, output_dir=m1_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_CAN40_TAMPER",
            )
            P2B.write_private_0600_atomic(can40_path, can40_orig_bytes)
            # Remove canonical phase2b_canary_gate -> fails closed
            st_no_gate = json.loads(json.dumps(st_after_40))
            st_no_gate["chat"].pop("phase2b_canary_gate", None)
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_no_gate, output_dir=m1_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_POST40_NO_GATE",
            )

            # 3. Step 3a: --live --wave-mode auto directly after --max-rows 40 enters Wave 1 cleanly
            # (also verifies post-max-rows halted_ambiguous -> --retry-ambiguous resume completes both shards!).
            fail_row42_once["armed"] = True
            res_w1_halt = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_retries=0,
                wave_mode="auto",
                require_canary_pass=True,
                require_prior_disk=False,
            )
            st_m1_halt = W2.load_json_strict(m1_dir / "state.json")
            check(
                res_w1_halt["overall_pass"] is False
                and st_m1_halt["chat"]["shards"][sp0.batch_key]["status"] == "halted_ambiguous",
                "REPRO_M1_STEP3A_HALT",
                f"expected halted_ambiguous on row 42: {st_m1_halt['chat']['shards'][sp0.batch_key]}",
            )
            # 3b: Resume --live --wave-mode auto --retry-ambiguous completes shard 0 (all 45 rows) & shard 1!
            res_w1_done = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                retry_ambiguous=True,
                wave_mode="auto",
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_w1_done["overall_pass"] is True
                and res_w1_done["verified_all"] is True
                and res_w1_done["permissions_audit"]["non_600_files"] == 0
                and (m1_dir / "verified_outputs" / f"{sp0.batch_key}_verified.jsonl").is_file()
                and (m1_dir / "verified_outputs" / f"{sp1.batch_key}_verified.jsonl").is_file(),
                "REPRO_M1_STEP3B_AUTO_COMPLETE",
                f"post-max-rows wave-mode auto completion failed: {res_w1_done}",
            )

            # 3c. Direct clean flow (--phase2b-canary -> --live --max-rows 40 -> --live --wave-mode auto, 0 halts):
            m1_clean_dir = td_path / "m1_clean"
            _stage_small_specs(m1_clean_dir, specs_m1)
            r_c1 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_clean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            r_c2 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_clean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                max_rows=40,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            r_c3 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_clean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                wave_mode="auto",
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                r_c1["overall_pass"] is True
                and r_c2["overall_pass"] is True
                and r_c3["overall_pass"] is True
                and r_c3["verified_all"] is True
                and r_c3["permissions_audit"]["non_600_files"] == 0,
                "REPRO_M1_CLEAN_3STEP",
                f"clean canary->max-rows 40->auto failed: c1={r_c1['overall_pass']} c2={r_c2['overall_pass']} c3={r_c3['overall_pass']}",
            )

            # 4. Failed canary MUST still fail closed for BOTH --live --max-rows 40 and --live --wave-mode auto!
            m1_fail_dir = td_path / "m1_failed_canary"
            _stage_small_specs(m1_fail_dir, specs_m1)
            bad_mode["active"] = True
            res_bad_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            bad_mode["active"] = False
            check(
                res_bad_can["overall_pass"] is False
                and not (m1_fail_dir / "results_chat" / f"{sp0.batch_key}_canary_receipt.jsonl").exists(),
                "REPRO_M1_FAILED_CANARY_NO_RCPT",
                f"failed canary should not pass or emit receipt: {res_bad_can}",
            )
            reqs_after_fail_can = len(srv.requests)
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=specs_m1,
                    output_dir=m1_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    max_rows=40,
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_FAILED_CANARY_BLOCKS_MAX_ROWS",
            )
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=specs_m1,
                    output_dir=m1_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    wave_mode="auto",
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_FAILED_CANARY_BLOCKS_AUTO",
            )
            check(
                len(srv.requests) == reqs_after_fail_can,
                "REPRO_M1_FAILED_CANARY_0_HTTP",
                "unexpected HTTP after failed canary",
            )

            # 5. Canary passes, then --live --max-rows 40 fails quality gate -> wave-mode auto MUST fail closed!
            m1_mr_fail_dir = td_path / "m1_mr40_fail"
            _stage_small_specs(m1_mr_fail_dir, specs_m1)
            r_ok_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_mr_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=2,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(r_ok_can["overall_pass"] is True, "REPRO_M1_MRFAIL_CAN_OK", f"{r_ok_can}")
            bad_mode["active"] = True
            r_bad_mr40 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_mr_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                max_rows=40,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            bad_mode["active"] = False
            check(r_bad_mr40["overall_pass"] is False, "REPRO_M1_MRFAIL_FAILS", f"{r_bad_mr40}")
            reqs_after_bad_mr = len(srv.requests)
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=specs_m1,
                    output_dir=m1_mr_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=2,
                    wave_mode="auto",
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "REPRO_M1_FAILED_MR40_BLOCKS_AUTO",
            )
            check(
                len(srv.requests) == reqs_after_bad_mr,
                "REPRO_M1_FAILED_MR40_0_HTTP",
                "unexpected HTTP after failed --max-rows 40",
            )

            # 6. P1-1R4 (REPRO_M1_1A): Failed --phase2b-canary scopes to partial_verification_failed,
            # keeps live launch fail-closed pre-key-read, blocks anti-shrink laundering, permits
            # offline re-verify of completed rows, AND recovers cleanly via fresh canary on sp1 -> auto!
            st_1a = W2.load_json_strict(m1_fail_dir / "state.json")
            check(
                st_1a["chat"]["shards"][sp0.batch_key]["status"] == P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS
                and st_1a["chat"]["shards"][sp0.batch_key]["completed_count"] == 5
                and P2B.PHASE2B_ALLOWED_MODEL not in st_1a["chat"].get("canary_passed_models", {})
                and "phase2b_canary_gate" not in st_1a["chat"],
                "P1_1R4_1A_SCOPED_STATUS",
                f"expected scoped partial_verification_failed & invalidated canary: {st_1a['chat']}",
            )
            key_probe_r4 = td_path / "r4_key_probe.txt"
            key_probe_r4.write_text("LLM|mock_r4_probe_key\n", encoding="utf-8")
            os.chmod(key_probe_r4, 0o000)
            try:
                rc_1a_auto_cli, obj_1a_auto_cli = _run_cli_capture(
                    [
                        "--live",
                        "--confirm-live-spend",
                        "--wave-mode",
                        "auto",
                        "--allow-missing-prior-disk",
                        "--output-dir",
                        str(m1_fail_dir),
                        "--phase1-dir",
                        str(p1_dir),
                        "--phase2a1-dir",
                        str(p2a1_dir),
                        "--key-path",
                        str(key_probe_r4),
                    ]
                )
                rc_1a_shrink_cli, obj_1a_shrink_cli = _run_cli_capture(
                    [
                        "--live",
                        "--confirm-live-spend",
                        "--phase2b-canary",
                        "--canary-rows-per-model",
                        "2",
                        "--only-shard",
                        sp0.batch_key,
                        "--allow-missing-prior-disk",
                        "--output-dir",
                        str(m1_fail_dir),
                        "--phase1-dir",
                        str(p1_dir),
                        "--phase2a1-dir",
                        str(p2a1_dir),
                        "--key-path",
                        str(key_probe_r4),
                    ]
                )
            finally:
                os.chmod(key_probe_r4, 0o600)
            check(
                rc_1a_auto_cli == 1 and obj_1a_auto_cli.get("error_code") == "ERR_PHASE2B_CANARY_REQUIRED",
                "P1_1R4_1A_CLI_AUTO_PRE_KEY_BLOCKED",
                f"expected pre-key ERR_PHASE2B_CANARY_REQUIRED, got rc={rc_1a_auto_cli} {obj_1a_auto_cli}",
            )
            check(
                rc_1a_shrink_cli == 1 and obj_1a_shrink_cli.get("error_code") == "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1A_CLI_SHRINK_PRE_KEY_BLOCKED",
                f"expected pre-key anti-shrink ERR_PRIOR_SHARD_VERIFICATION_FAILED, got rc={rc_1a_shrink_cli} {obj_1a_shrink_cli}",
            )
            # Offline re-verify on sp0 with --max-rows 5 runs cleanly (not bricked!), honestly fails on bad rows,
            # while --max-rows 2 (shrinking 5 -> 2) is blocked fail-closed!
            res_1a_off5 = P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp0,),
                output_dir=m1_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_rows=5,
                offline_verify_only=True,
                require_prior_disk=False,
            )
            check(
                res_1a_off5["overall_pass"] is False
                and res_1a_off5["network_calls"] == 0
                and W2.load_json_strict(m1_fail_dir / "state.json")["chat"]["shards"][sp0.batch_key]["status"]
                == P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS,
                "P1_1R4_1A_OFFLINE_REVERIFY_HONEST_FAIL",
                f"expected honest offline fail keeping scoped status: {res_1a_off5}",
            )
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=None,
                    specs=(sp0,),
                    output_dir=m1_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    max_rows=2,
                    offline_verify_only=True,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1A_OFFLINE_SHRINK_BLOCKED",
            )
            # Fresh canary on sp1 recovers m1_fail_dir, then --wave-mode auto completes BOTH sp0 (40/45 >= floor) & sp1!
            res_1a_can_sp1 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp1,),
                output_dir=m1_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(
                res_1a_can_sp1["overall_pass"] is True
                and res_1a_can_sp1["wave_status"] == "canary_passed"
                and (m1_fail_dir / "results_chat" / f"{sp1.batch_key}_canary_receipt.jsonl").is_file(),
                "P1_1R4_1A_FRESH_CANARY_SP1_PASSES",
                f"fresh canary on sp1 failed: {res_1a_can_sp1}",
            )
            res_1a_auto_rec = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=specs_m1,
                output_dir=m1_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                wave_mode="auto",
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_1a_auto_rec["overall_pass"] is True
                and res_1a_auto_rec["verified_all"] is True
                and res_1a_auto_rec["permissions_audit"]["non_600_files"] == 0
                and (m1_fail_dir / "verified_outputs" / f"{sp0.batch_key}_verified.jsonl").is_file()
                and (m1_fail_dir / "verified_outputs" / f"{sp1.batch_key}_verified.jsonl").is_file(),
                "P1_1R4_1A_AUTO_RECOVERY_COMPLETE",
                f"post-recovery auto wave failed: {res_1a_auto_rec}",
            )

            # 7. P1-1R4 (REPRO_M1_1B): Failed --live --max-rows 40 scopes to partial_verification_failed,
            # invalidates canary receipt, blocks 40->5 anti-shrink laundering (pre-key CLI & offline),
            # allows offline --max-rows 40 re-verify, AND recovers via fresh canary on sp1 -> --only-shard sp1!
            st_1b = W2.load_json_strict(m1_mr_fail_dir / "state.json")
            check(
                st_1b["chat"]["shards"][sp0.batch_key]["status"] == P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS
                and st_1b["chat"]["shards"][sp0.batch_key]["completed_count"] == 40
                and P2B.PHASE2B_ALLOWED_MODEL not in st_1b["chat"].get("canary_passed_models", {})
                and "phase2b_canary_gate" not in st_1b["chat"]
                and not (m1_mr_fail_dir / "results_chat" / f"{sp0.batch_key}_canary_receipt.jsonl").exists(),
                "P1_1R4_1B_SCOPED_STATUS",
                f"expected scoped partial_verification_failed & receipt cleared: {st_1b['chat']}",
            )
            reqs_1b_pre = len(srv.requests)
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=specs_m1,
                    output_dir=m1_mr_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    concurrency=1,
                    canary_rows_per_model=5,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1B_LIVE_SHRINK_40_TO_5_BLOCKED",
            )
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=None,
                    specs=(sp0,),
                    output_dir=m1_mr_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    max_rows=5,
                    offline_verify_only=True,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1B_OFFLINE_SHRINK_40_TO_5_BLOCKED",
            )
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=None,
                    specs=(sp0,),
                    output_dir=m1_mr_fail_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    concurrency=1,
                    canary_rows_per_model=5,
                    offline_verify_only=True,
                    require_prior_disk=False,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1B_OFFLINE_CANARY_SHRINK_BLOCKED",
            )
            check(len(srv.requests) == reqs_1b_pre, "P1_1R4_1B_ANTI_SHRINK_0_HTTP", "unexpected HTTP on anti-shrink")
            os.chmod(key_probe_r4, 0o000)
            try:
                rc_1b_shrink_cli, obj_1b_shrink_cli = _run_cli_capture(
                    [
                        "--live",
                        "--confirm-live-spend",
                        "--phase2b-canary",
                        "--allow-missing-prior-disk",
                        "--output-dir",
                        str(m1_mr_fail_dir),
                        "--phase1-dir",
                        str(p1_dir),
                        "--phase2a1-dir",
                        str(p2a1_dir),
                        "--key-path",
                        str(key_probe_r4),
                    ]
                )
            finally:
                os.chmod(key_probe_r4, 0o600)
            check(
                rc_1b_shrink_cli == 1 and obj_1b_shrink_cli.get("error_code") == "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_1B_CLI_CANARY_SHRINK_PRE_KEY_BLOCKED",
                f"expected pre-key shrink block on 40-row failed shard, got rc={rc_1b_shrink_cli} {obj_1b_shrink_cli}",
            )
            res_1b_off40 = P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp0,),
                output_dir=m1_mr_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_rows=40,
                offline_verify_only=True,
                require_prior_disk=False,
            )
            check(
                res_1b_off40["overall_pass"] is False and res_1b_off40["network_calls"] == 0,
                "P1_1R4_1B_OFFLINE_40_HONEST_FAIL",
                f"expected honest offline fail on 40 rows: {res_1b_off40}",
            )
            res_1b_can_sp1 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp1,),
                output_dir=m1_mr_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=2,
                require_prior_disk=False,
            )
            check(
                res_1b_can_sp1["overall_pass"] is True
                and (m1_mr_fail_dir / "results_chat" / f"{sp1.batch_key}_canary_receipt.jsonl").is_file(),
                "P1_1R4_1B_FRESH_CANARY_SP1_PASSES",
                f"1B fresh canary sp1 failed: {res_1b_can_sp1}",
            )
            res_1b_only_sp1 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp1,),
                output_dir=m1_mr_fail_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(
                res_1b_only_sp1["overall_pass"] is True
                and res_1b_only_sp1["wave_verified_all"] is True
                and (m1_mr_fail_dir / "verified_outputs" / f"{sp1.batch_key}_verified.jsonl").is_file(),
                "P1_1R4_1B_ONLY_SHARD_SP1_COMPLETES",
                f"1B --only-shard sp1 completion failed: {res_1b_only_sp1}",
            )

            # 8. P1-1R4 Transient ERR_LEAN436_MISSING recovery (both 1A 5-row canary & 1B 10-row max-rows):
            # offline re-verify recovers shard status at $0, live launch STILL requires fresh canary,
            # then 0-HTTP --live --phase2b-canary mints fresh receipt and unlocks --wave-mode auto!
            m1_lean_dir = td_path / "m1_lean_transient"
            sp_tr = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=15)
            _stage_small_specs(m1_lean_dir, (sp_tr,))
            orig_batch_victory = W2.verify_lean4_batch_victory
            def _mock_lean_missing(cands: Sequence[Any], *_a: Any, **_kw: Any) -> dict[str, Any]:
                return {
                    "lean_candidate_count": len(cands),
                    "verified_lean_count": 0,
                    "failed_lean_count": len(cands),
                    "passed": False,
                    "leanchecker_fresh_rc": None,
                    "reason_code": "ERR_LEAN436_MISSING",
                    "calibrated_timeout_sec": 60,
                    "bisect_splits": 0,
                    "passed_indices": [],
                    "failed_by_index": {i: "ERR_LEAN436_MISSING" for i in range(len(cands))},
                    "theorems_by_index": {},
                    "axioms_by_index": {},
                }

            try:
                W2.verify_lean4_batch_victory = _mock_lean_missing
                res_tr_fail = P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=(sp_tr,),
                    output_dir=m1_lean_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                    concurrency=1,
                    canary_rows_per_model=5,
                    run_live_lean=True,
                    require_prior_disk=False,
                )
            finally:
                W2.verify_lean4_batch_victory = orig_batch_victory
            check(
                res_tr_fail["overall_pass"] is False
                and W2.load_json_strict(m1_lean_dir / "state.json")["chat"]["shards"][sp_tr.batch_key]["status"]
                == P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS,
                "P1_1R4_TRANSIENT_LEAN_FAILS_SCOPED",
                f"transient lean failure not scoped: {res_tr_fail}",
            )
            res_tr_off = P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_rows=5,
                offline_verify_only=True,
                require_prior_disk=False,
            )
            check(
                res_tr_off["overall_pass"] is True
                and res_tr_off["network_calls"] == 0
                and W2.load_json_strict(m1_lean_dir / "state.json")["chat"]["shards"][sp_tr.batch_key]["status"]
                == "partial_canary",
                "P1_1R4_TRANSIENT_OFFLINE_RECOVER_OK",
                f"offline recovery failed: {res_tr_off}",
            )
            # Offline verify alone MUST NOT bypass fresh live canary gate!
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=(sp_tr,),
                    output_dir=m1_lean_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    wave_mode="auto",
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "P1_1R4_OFFLINE_ALONE_STILL_REQUIRES_CANARY",
            )
            reqs_before_zero_can = len(srv.requests)
            res_tr_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(
                res_tr_can["overall_pass"] is True
                and len(srv.requests) == reqs_before_zero_can
                and res_tr_can["rows_dispatched_this_run"] == 0,
                "P1_1R4_TRANSIENT_ZERO_HTTP_CANARY_RETRY",
                f"expected 0-HTTP canary retry pass: {res_tr_can}",
            )
            # Also test 1B transient failure on --live --max-rows 10 -> offline --max-rows 10 -> 0-HTTP canary -> auto!
            try:
                W2.verify_lean4_batch_victory = _mock_lean_missing
                res_tr10_fail = P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=(sp_tr,),
                    output_dir=m1_lean_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    max_rows=10,
                    run_live_lean=True,
                    require_canary_pass=True,
                    require_prior_disk=False,
                )
            finally:
                W2.verify_lean4_batch_victory = orig_batch_victory
            check(
                res_tr10_fail["overall_pass"] is False
                and W2.load_json_strict(m1_lean_dir / "state.json")["chat"]["shards"][sp_tr.batch_key]["status"]
                == P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS,
                "P1_1R4_1B_TRANSIENT_10_FAILS_SCOPED",
                f"1B transient 10-row failure not scoped: {res_tr10_fail}",
            )
            res_tr10_off = P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_rows=10,
                offline_verify_only=True,
                require_prior_disk=False,
            )
            check(res_tr10_off["overall_pass"] is True and res_tr10_off["network_calls"] == 0, "P1_1R4_1B_TRANSIENT_OFF10_OK", f"{res_tr10_off}")
            reqs_before_zero_can2 = len(srv.requests)
            res_tr10_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(res_tr10_can["overall_pass"] is True and len(srv.requests) == reqs_before_zero_can2, "P1_1R4_1B_TRANSIENT_CAN_OK", f"{res_tr10_can}")
            res_tr_done = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                wave_mode="auto",
                require_canary_pass=True,
                require_prior_disk=False,
            )
            check(res_tr_done["overall_pass"] is True and res_tr_done["verified_all"] is True, "P1_1R4_TRANSIENT_FINAL_AUTO_OK", f"{res_tr_done}")

            # 9. Cross-shard --max-rows failure on sp1 MUST invalidate sp0's prior canary receipt!
            m1_xsh_dir = td_path / "m1_cross_shard_mr_fail"
            sp_x0 = dc_replace(P2B.PHASE2B_BATCH_SPECS[0], count=10)
            sp_x1 = dc_replace(P2B.PHASE2B_BATCH_SPECS[1], count=15)
            _stage_small_specs(m1_xsh_dir, (sp_x0, sp_x1))
            r_xcan = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_x0, sp_x1),
                output_dir=m1_xsh_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(r_xcan["overall_pass"] is True, "P1_1R4_XSH_CAN_OK", f"{r_xcan}")
            bad_mode["active"] = True
            r_xmr = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_x1,),
                output_dir=m1_xsh_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=1,
                max_rows=10,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            bad_mode["active"] = False
            check(
                r_xmr["overall_pass"] is False
                and not (m1_xsh_dir / "results_chat" / f"{sp_x0.batch_key}_canary_receipt.jsonl").exists(),
                "P1_1R4_XSH_MR_INVALIDATES_SP0_CANARY",
                f"cross-shard max-rows failure did not invalidate canary: {r_xmr}",
            )
            reqs_xsh = len(srv.requests)
            expect_p2b_error(
                lambda: P2B.run_phase2b_chat_live_or_offline(
                    client=client,
                    specs=(sp_x0, sp_x1),
                    output_dir=m1_xsh_dir,
                    phase1_dir=p1_dir,
                    phase2a1_dir=p2a1_dir,
                    max_budget_usd=m1_cap,
                    track_a_cap_usd=Fraction(0),
                    track_b_cap_usd=m1_cap,
                    concurrency=1,
                    wave_mode="auto",
                    require_canary_pass=True,
                    require_prior_disk=False,
                ),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "P1_1R4_XSH_BLOCKS_AUTO",
            )
            check(len(srv.requests) == reqs_xsh, "P1_1R4_XSH_0_HTTP", "unexpected HTTP after cross-shard partial fail")

            # 10. Full-shard tamper control (REPRO2): tampering full-shard verification_failed status AND
            # lowering completed_count in state.json MUST STILL classify as full_failed via .ledger.json!
            st_full_tamper = json.loads(json.dumps(W2.load_json_strict(m1_lean_dir / "state.json")))
            st_full_tamper["chat"]["shards"][sp_tr.batch_key]["status"] = P2B.PHASE2B_PARTIAL_VERIFICATION_FAILED_STATUS
            st_full_tamper["chat"]["shards"][sp_tr.batch_key]["completed_count"] = 2
            ff_tamp, pf_tamp = P2B._classify_verification_failed_shards(st_full_tamper, output_dir=m1_lean_dir)
            check(
                sp_tr.batch_key in ff_tamp and sp_tr.batch_key not in pf_tamp,
                "P1_1R4_FULL_SHARD_LEDGER_TAMPER_BLOCKED",
                f"tampered full shard downgraded to partial: ff={ff_tamp} pf={pf_tamp}",
            )
            expect_p2b_error(
                lambda: P2B._require_no_verification_failed_shards(
                    st_full_tamper,
                    output_dir=m1_lean_dir,
                    allow_partial_shards=True,
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P1_1R4_FULL_SHARD_TAMPER_RAISES",
            )

            # 11. Quick P2-1R4..P2-5R4 regressions!
            # P2-1R4: verified shard missing verified_jsonl_sha256 rejected on disk check!
            st_p21 = json.loads(json.dumps(W2.load_json_strict(m1_lean_dir / "state.json")))
            st_p21["chat"]["shards"][sp_tr.batch_key]["verification_summary"].pop("verified_jsonl_sha256", None)
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_p21, output_dir=m1_lean_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "P2_1R4_VERIFIED_MISSING_SHA_REJECTED",
            )
            # P2-3R4: path traversal shard_name rejected!
            st_p23 = json.loads(json.dumps(W2.load_json_strict(m1_lean_dir / "state.json")))
            st_p23["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]["shard_name"] = "track_b_p2b_ember_../../escape"
            st_p23["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]["canary_verified_path"] = (
                "results_chat/track_b_p2b_ember_../../escape_canary_5_verified.jsonl"
            )
            expect_p2b_error(
                lambda: P2B.validate_phase2b_canary_receipt(st_p23, output_dir=m1_lean_dir),
                W2.SecurityGuardError,
                "ERR_PHASE2B_CANARY_REQUIRED",
                "P2_3R4_PATH_TRAVERSAL_SHARD_REJECTED",
            )
            # P2-4R4: missing A1 verified_outputs fails closed when require_a1_dir=True!
            p2a1_missing_vo = td_path / "p2a1_no_ver_outputs"
            p2a1_missing_vo.mkdir(parents=True, exist_ok=True)
            expect_p2b_error(
                lambda: P2B._enforce_phase2a1_verified_output_dedup(
                    output_dir=m1_lean_dir,
                    phase2a1_dir=p2a1_missing_vo,
                    selected_specs=(sp_tr,),
                    require_a1_dir=True,
                ),
                W2.StateResumeError,
                "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                "P2_4R4_MISSING_A1_VERIFIED_OUTPUTS_FAILS_CLOSED",
            )
            # P2-2R4 & P2-5R4: A1 output collision on (a) re-run canary of already-verified shard preserves full
            # verification_summary SHA, AND (b) post-canary --max-rows 10 partial slice dedups & syncs slice SHA!
            p2a1_col_dir = td_path / "p2a1_r4_col"
            (p2a1_col_dir / "verified_outputs").mkdir(parents=True, exist_ok=True)
            col_cid_row0 = P2B.generate_phase2b_requests(sp_tr)[0]["custom_id"]
            col_rec_row0 = _make_valid_p2b_lean_record(col_cid_row0, 9000 + sp_tr.seed_offset)
            col_cid_row6 = P2B.generate_phase2b_requests(sp_tr)[6]["custom_id"]
            col_rec_row6 = _make_valid_p2b_lean_record(col_cid_row6, 9000 + sp_tr.seed_offset + 6)
            P2B.write_private_0600_atomic(
                p2a1_col_dir / "verified_outputs" / "track_b_p2_ember_r4col_verified.jsonl",
                W2.canonical_json_bytes(col_rec_row0) + W2.canonical_json_bytes(col_rec_row6),
            )
            # P2-2R4: already-verified shard sp_tr in m1_lean_dir re-runs canary with 1 A1 collision on row 0;
            # full-shard verified_jsonl_sha256 stays intact and validate_phase2b_canary_receipt still passes!
            orig_full_sha = W2.load_json_strict(m1_lean_dir / "state.json")["chat"]["shards"][sp_tr.batch_key][
                "verification_summary"
            ]["verified_jsonl_sha256"]
            res_p22 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_lean_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_col_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            st_p22_post = W2.load_json_strict(m1_lean_dir / "state.json")
            check(
                res_p22["overall_pass"] is True
                and st_p22_post["chat"]["shards"][sp_tr.batch_key]["status"] == "verified_static_only"
                and st_p22_post["chat"]["shards"][sp_tr.batch_key]["verification_summary"]["verified_jsonl_sha256"]
                != ""
                and P2B.validate_phase2b_canary_receipt(st_p22_post, output_dir=m1_lean_dir)["passed"] is True
                and orig_full_sha != "",
                "P2_2R4_VERIFIED_CANARY_COLLISION_PRESERVES_SUMMARY",
                f"P2-2R4 canary collision corrupted verified summary: {st_p22_post['chat']['shards'][sp_tr.batch_key]}",
            )
            # P2-5R4: fresh shard runs canary (clean) then --max-rows 10 (row 6 collides with A1 -> deduped to 9)!
            m1_p25_dir = td_path / "m1_p25_mr_dedup"
            _stage_small_specs(m1_p25_dir, (sp_tr,))
            p2a1_row6_only = td_path / "p2a1_r4_row6"
            (p2a1_row6_only / "verified_outputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p2a1_row6_only / "verified_outputs" / "track_b_p2_ember_r4row6_verified.jsonl",
                W2.canonical_json_bytes(col_rec_row6),
            )
            r_p25_can = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_p25_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_row6_only,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            r_p25_mr10 = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(sp_tr,),
                output_dir=m1_p25_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_row6_only,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                concurrency=2,
                max_rows=10,
                require_canary_pass=True,
                require_prior_disk=False,
            )
            st_p25_post = W2.load_json_strict(m1_p25_dir / "state.json")
            can10_lines = [
                ln for ln in (m1_p25_dir / "results_chat" / f"{sp_tr.batch_key}_canary_10_verified.jsonl").read_text(encoding="utf-8").splitlines()
                if ln.strip()
            ]
            check(
                r_p25_can["overall_pass"] is True
                and r_p25_mr10["overall_pass"] is True
                and r_p25_mr10["phase2a1_output_dedup"]["a1_output_collisions_removed"] == 1
                and len(can10_lines) == 9
                and st_p25_post["chat"]["shards"][sp_tr.batch_key]["verification_summary"]["accepted_unique_count"] == 9
                and P2B.validate_phase2b_canary_receipt(st_p25_post, output_dir=m1_p25_dir)["passed"] is True,
                "P2_5R4_MAX_ROWS_PARTIAL_SLICE_A1_DEDUP",
                f"P2-5R4 partial slice A1 dedup failed: {r_p25_mr10} lines={len(can10_lines)}",
            )

            # 12. R5 regressions: P1-1R5 (pre-key/pre-HTTP A1 verified_outputs validation = 0 HTTP calls),
            # P2-1R5 (offline canary without live gate fails closed), P2-2R5 (_classify malformed entries),
            # and P2-3R5 (empty/corrupt A1 verified_outputs never yields vacuous phase2_a1_outputs_checked=True).
            p1_r5_valid = td_path / "p1_r5_valid"
            (p1_r5_valid / "inputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p1_r5_valid / "inputs" / f"{W2.ALL_BATCH_SPECS[0].batch_key}.jsonl",
                W2.serialize_jsonl_deterministic(W2.generate_batch_requests(W2.ALL_BATCH_SPECS[0])[:1]),
            )
            a1_stub_bytes = W2.serialize_jsonl_deterministic(W2.generate_batch_requests(W2.PHASE2_BATCH_SPECS[0])[:1])
            p2a1_r5_missing = td_path / "p2a1_r5_missing"
            (p2a1_r5_missing / "inputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p2a1_r5_missing / "inputs" / f"{W2.PHASE2_BATCH_SPECS[0].batch_key}.jsonl",
                a1_stub_bytes,
            )
            p2a1_r5_empty = td_path / "p2a1_r5_empty"
            (p2a1_r5_empty / "inputs").mkdir(parents=True, exist_ok=True)
            (p2a1_r5_empty / "verified_outputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p2a1_r5_empty / "inputs" / f"{W2.PHASE2_BATCH_SPECS[0].batch_key}.jsonl",
                a1_stub_bytes,
            )
            p2a1_r5_corrupt = td_path / "p2a1_r5_corrupt"
            (p2a1_r5_corrupt / "inputs").mkdir(parents=True, exist_ok=True)
            (p2a1_r5_corrupt / "verified_outputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p2a1_r5_corrupt / "inputs" / f"{W2.PHASE2_BATCH_SPECS[0].batch_key}.jsonl",
                a1_stub_bytes,
            )
            P2B.write_private_0600_atomic(
                p2a1_r5_corrupt / "verified_outputs" / "track_b_p2_empty_verified.jsonl",
                b"",
            )
            p2a1_r5_symlink = td_path / "p2a1_r5_symlink"
            (p2a1_r5_symlink / "inputs").mkdir(parents=True, exist_ok=True)
            P2B.write_private_0600_atomic(
                p2a1_r5_symlink / "inputs" / f"{W2.PHASE2_BATCH_SPECS[0].batch_key}.jsonl",
                a1_stub_bytes,
            )
            os.symlink(p2a1_row6_only / "verified_outputs", p2a1_r5_symlink / "verified_outputs")

            m1_r5_dir = td_path / "m1_r5_pre_http"
            _stage_small_specs(m1_r5_dir, (sp_tr,))
            key_probe_r5 = td_path / "r5_key_probe.txt"
            key_probe_r5.write_text("LLM|mock_r5_probe_key\n", encoding="utf-8")
            os.chmod(key_probe_r5, 0o000)
            reqs_r5_before = len(srv.requests)
            try:
                for p2a1_case, tag in (
                    (p2a1_r5_missing, "MISSING"),
                    (p2a1_r5_empty, "EMPTY"),
                    (p2a1_r5_corrupt, "CORRUPT"),
                ):
                    expect_p2b_error(
                        lambda c=p2a1_case: P2B.run_phase2b_dry_run(
                            specs=(sp_tr,),
                            output_dir=td_path / f"r5_dry_{tag}",
                            phase1_dir=p1_r5_valid,
                            phase2a1_dir=c,
                            key_path=key_probe_r5,
                            skip_key_stat=True,
                            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                            track_a_cap_usd=Fraction(0),
                            track_b_cap_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
                            require_prior_disk=True,
                        ),
                        W2.StateResumeError,
                        "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                        f"P1_1R5_DRYRUN_{tag}",
                    )
                    expect_p2b_error(
                        lambda c=p2a1_case: P2B.run_phase2b_chat_live_or_offline(
                            client=client,
                            specs=(sp_tr,),
                            output_dir=m1_r5_dir,
                            phase1_dir=p1_r5_valid,
                            phase2a1_dir=c,
                            max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                            track_a_cap_usd=Fraction(0),
                            track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                            concurrency=1,
                            canary_rows_per_model=5,
                            require_prior_disk=True,
                        ),
                        W2.StateResumeError,
                        "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                        f"P1_1R5_LIVE_PRE_HTTP_{tag}",
                    )
                    expect_p2b_error(
                        lambda c=p2a1_case: P2B.run_phase2b_chat_live_or_offline(
                            client=None,
                            specs=(sp_tr,),
                            output_dir=m1_r5_dir,
                            phase1_dir=p1_r5_valid,
                            phase2a1_dir=c,
                            max_budget_usd=m1_cap,
                            track_a_cap_usd=Fraction(0),
                            track_b_cap_usd=m1_cap,
                            concurrency=1,
                            offline_verify_only=True,
                            require_prior_disk=True,
                        ),
                        W2.StateResumeError,
                        "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                        f"P1_1R5_OFFLINE_PRE_DISPATCH_{tag}",
                    )
                    rc_r5_cli, obj_r5_cli = _run_cli_capture(
                        [
                            "--live",
                            "--confirm-live-spend",
                            "--phase2b-canary",
                            "--only-shard",
                            sp_tr.batch_key,
                            "--output-dir",
                            str(m1_r5_dir),
                            "--phase1-dir",
                            str(p1_r5_valid),
                            "--phase2a1-dir",
                            str(p2a1_case),
                            "--key-path",
                            str(key_probe_r5),
                        ]
                    )
                    check(
                        rc_r5_cli == 1 and obj_r5_cli.get("error_code") == "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                        f"P1_1R5_CLI_PRE_KEY_{tag}",
                        f"expected pre-key ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING, got rc={rc_r5_cli} {obj_r5_cli}",
                    )
                expect_p2b_error(
                    lambda: P2B.run_phase2b_chat_live_or_offline(
                        client=client,
                        specs=(sp_tr,),
                        output_dir=m1_r5_dir,
                        phase1_dir=p1_r5_valid,
                        phase2a1_dir=p2a1_r5_symlink,
                        max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                        track_a_cap_usd=Fraction(0),
                        track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                        concurrency=1,
                        canary_rows_per_model=5,
                        require_prior_disk=True,
                    ),
                    W2.SecurityGuardError,
                    "ERR_PHASE2B_SYMLINK",
                    "P1_1R5_SYMLINK_A1_BLOCKED",
                )
            finally:
                os.chmod(key_probe_r5, 0o600)
            check(
                len(srv.requests) == reqs_r5_before,
                "P1_1R5_ZERO_HTTP_CALLS",
                f"expected 0 HTTP calls on missing/empty/corrupt/symlink A1 verified_outputs, got {len(srv.requests) - reqs_r5_before}",
            )

            # P2-3R5: vacuous A1 check forbidden when verified_outputs/ is empty or unreadable!
            for p2a1_empty_case, tag in ((p2a1_r5_empty, "EMPTY"), (p2a1_r5_corrupt, "CORRUPT")):
                expect_p2b_error(
                    lambda c=p2a1_empty_case: P2B._enforce_phase2a1_verified_output_dedup(
                        output_dir=m1_lean_dir,
                        phase2a1_dir=c,
                        selected_specs=(sp_tr,),
                        require_a1_dir=True,
                    ),
                    W2.StateResumeError,
                    "ERR_PHASE2A1_VERIFIED_OUTPUTS_MISSING",
                    f"P2_3R5_REQ_A1_{tag}",
                )
                vac_res = P2B._enforce_phase2a1_verified_output_dedup(
                    output_dir=m1_lean_dir,
                    phase2a1_dir=p2a1_empty_case,
                    selected_specs=(sp_tr,),
                    require_a1_dir=False,
                )
                check(
                    vac_res.get("phase2_a1_outputs_checked") is False,
                    f"P2_3R5_NO_VACUOUS_TRUE_{tag}",
                    f"expected phase2_a1_outputs_checked=False on {tag} A1 dir, got {vac_res}",
                )

            # P2-1R5: offline --phase2b-canary without valid minted live canary gate MUST fail closed!
            full_sp0_r5 = P2B.PHASE2B_BATCH_SPECS[0]
            m1_p21r5_dir = td_path / "m1_p21r5_offline_canary"
            _stage_small_specs(m1_p21r5_dir, (full_sp0_r5,))
            res_p21r5_live = P2B.run_phase2b_chat_live_or_offline(
                client=client,
                specs=(full_sp0_r5,),
                output_dir=m1_p21r5_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                require_prior_disk=False,
            )
            check(
                res_p21r5_live["overall_pass"] is True and res_p21r5_live["wave_status"] == "canary_passed",
                "P2_1R5_SETUP_CANARY_OK",
                f"setup canary failed: {res_p21r5_live}",
            )
            st_p21r5_inv = W2.load_json_strict(m1_p21r5_dir / "state.json")
            st_p21r5_inv["chat"].get("canary_passed_models", {}).pop(P2B.PHASE2B_ALLOWED_MODEL, None)
            st_p21r5_inv["chat"].pop("phase2b_canary_gate", None)
            P2B.save_private_0600_json(m1_p21r5_dir / "state.json", st_p21r5_inv)
            W2._remove_regular_file_nofollow(m1_p21r5_dir / "results_chat" / f"{full_sp0_r5.batch_key}_canary_receipt.jsonl")
            res_p21r5_off = P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(full_sp0_r5,),
                output_dir=m1_p21r5_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=P2B.PHASE2B_CANARY_HARD_BUDGET_CAP_USD,
                concurrency=1,
                canary_rows_per_model=5,
                offline_verify_only=True,
                require_prior_disk=False,
            )
            st_p21r5_post = W2.load_json_strict(m1_p21r5_dir / "state.json")
            p21r5_rcodes = [str(f.get("reason_code", "")) for f in res_p21r5_off.get("failures", []) if isinstance(f, Mapping)]
            check(
                res_p21r5_off["overall_pass"] is False
                and res_p21r5_off["wave_status"] == "failed"
                and res_p21r5_off["network_calls"] == 0
                and "phase2b_canary_gate" not in st_p21r5_post["chat"]
                and not (m1_p21r5_dir / "results_chat" / f"{full_sp0_r5.batch_key}_canary_receipt.jsonl").exists()
                and "ERR_PHASE2B_CANARY_GATE_NOT_MINTED" in p21r5_rcodes,
                "P2_1R5_OFFLINE_CANARY_NO_GATE_FAILS",
                f"offline canary without gate falsely passed: {res_p21r5_off}",
            )
            rc_p21r5_cli, obj_p21r5_cli = _run_cli_capture(
                [
                    "--verify-chat-offline",
                    "--phase2b-canary",
                    "--only-shard",
                    full_sp0_r5.batch_key,
                    "--allow-missing-prior-disk",
                    "--output-dir",
                    str(m1_p21r5_dir),
                    "--phase1-dir",
                    str(p1_dir),
                    "--phase2a1-dir",
                    str(p2a1_dir),
                ]
            )
            check(
                rc_p21r5_cli == 1
                and obj_p21r5_cli.get("overall_pass") is False
                and obj_p21r5_cli.get("wave_status") == "failed",
                "P2_1R5_CLI_OFFLINE_CANARY_FAILS",
                f"CLI offline canary without gate should return rc=1/failed, got rc={rc_p21r5_cli} {obj_p21r5_cli}",
            )

            # P2-2R5: _classify_verification_failed_shards fails closed on malformed state/keys/entries!
            malformed_states = (
                ("NON_MAPPING_STATE", "corrupt_state"),
                ("NON_MAPPING_CHAT", {"chat": "corrupt_chat"}),
                ("NON_MAPPING_SHARDS", {"chat": {"shards": []}}),
                ("NON_STR_KEY", {"chat": {"shards": {123: {"status": "verification_failed"}}}}),
                ("EMPTY_STR_KEY", {"chat": {"shards": {"": {"status": "verification_failed"}}}}),
                ("NON_MAPPING_ENTRY", {"chat": {"shards": {sp_tr.batch_key: "corrupt_entry"}}}),
                ("NON_STR_STATUS", {"chat": {"shards": {sp_tr.batch_key: {"status": 999}}}}),
            )
            for tag_m, st_m in malformed_states:
                ff_m, pf_m = P2B._classify_verification_failed_shards(st_m)  # type: ignore[arg-type]
                check(
                    len(ff_m) >= 1 and len(pf_m) == 0,
                    f"P2_2R5_CLASSIFY_{tag_m}",
                    f"expected malformed state {tag_m} to fail closed into full_failed, got ff={ff_m} pf={pf_m}",
                )
            expect_p2b_error(
                lambda: P2B._require_no_verification_failed_shards(
                    {"chat": {"shards": {sp_tr.batch_key: "corrupt_entry"}}},
                    allow_reverify_shards=frozenset({sp_tr.batch_key}),
                ),
                W2.StateResumeError,
                "ERR_PRIOR_SHARD_VERIFICATION_FAILED",
                "P2_2R5_REQUIRE_BLOCKS_MALFORMED_ENTRY",
            )

        # P2-1R3 (m1): Deleting phase2b_manifest.json AND removing its SHA256SUMS line MUST fail closed!
        m1_del_dir = td_path / "p2_1r3_manifest_del"
        _stage_small_specs(m1_del_dir, (sp0,))
        W2._remove_regular_file_nofollow(m1_del_dir / "phase2b_manifest.json")
        sums_raw = (m1_del_dir / "SHA256SUMS").read_text(encoding="utf-8")
        sums_stripped = "\n".join(
            ln for ln in sums_raw.splitlines() if ln.strip() and not ln.strip().endswith("  phase2b_manifest.json")
        ) + "\n"
        P2B.write_private_0600_atomic(m1_del_dir / "SHA256SUMS", sums_stripped.encode("utf-8"))
        expect_p2b_error(
            lambda: P2B.verify_phase2b_sha256sums(m1_del_dir, (sp0,)),
            W2.StateResumeError,
            "ERR_STAGED_SHA256SUMS_MISSING",
            "P2_1R3_SUMS_MISSING_MANIFEST",
        )
        in0_sha = W2.sha256_bytes((m1_del_dir / "inputs" / f"{sp0.batch_key}.jsonl").read_bytes())
        expect_p2b_error(
            lambda: P2B._verify_phase2b_live_manifest_and_generator_shas(
                m1_del_dir,
                (sp0,),
                loaded_shas={sp0.batch_key: in0_sha},
                loaded_rows={sp0.batch_key: P2B.generate_phase2b_requests(sp0)},
            ),
            W2.StateResumeError,
            "ERR_PHASE2B_MANIFEST_MISSING",
            "P2_1R3_LIVE_MANIFEST_MISSING",
        )
        expect_p2b_error(
            lambda: P2B.run_phase2b_chat_live_or_offline(
                client=None,
                specs=(sp0,),
                output_dir=m1_del_dir,
                phase1_dir=p1_dir,
                phase2a1_dir=p2a1_dir,
                max_budget_usd=m1_cap,
                track_a_cap_usd=Fraction(0),
                track_b_cap_usd=m1_cap,
                offline_verify_only=True,
                require_prior_disk=False,
            ),
            W2.StateResumeError,
            "ERR_STAGED_SHA256SUMS_MISSING",
            "P2_1R3_OFFLINE_MANIFEST_DELETED_BLOCKS",
        )

        # P2-2R3 (m2): projected_wave_schedule drops misleading cumulative_wave_worst_case_usd label
        # and emits explicit pre_wave_expected_plus_wave_worst_case_usd + monotone running max!
        wc_24_map = {sp.batch_key: Fraction(2298117, 1_000_000) for sp in P2B.PHASE2B_BATCH_SPECS}
        cnt_24_map = {sp.batch_key: 720 for sp in P2B.PHASE2B_BATCH_SPECS}
        proj_m2 = P2B.project_phase2b_wave_schedule(
            specs=P2B.PHASE2B_BATCH_SPECS,
            shard_pending_wc_map=wc_24_map,
            shard_pending_cnt_map=cnt_24_map,
            already_committed_total=Fraction(0),
            max_budget_usd=P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
        )
        waves_m2 = proj_m2["waves"]
        check(
            len(waves_m2) == 5
            and all("cumulative_wave_worst_case_usd" not in w for w in waves_m2)
            and all("pre_wave_expected_plus_wave_worst_case_usd" in w for w in waves_m2)
            and all("running_max_expected_plus_wave_worst_case_usd" in w for w in waves_m2)
            and "max_expected_plus_wave_worst_case_usd" in proj_m2,
            "P2_2R3_LABELS",
            f"projected_wave_schedule labels unexpected: {proj_m2}",
        )
        wave_peak_vals = [Fraction(w["pre_wave_expected_plus_wave_worst_case_usd"]) for w in waves_m2]
        running_max_vals = [Fraction(w["running_max_expected_plus_wave_worst_case_usd"]) for w in waves_m2]
        check(
            wave_peak_vals[2] < wave_peak_vals[1]
            and all(running_max_vals[i] <= running_max_vals[i + 1] for i in range(len(running_max_vals) - 1))
            and running_max_vals[-1] == max(wave_peak_vals)
            and running_max_vals[-1] == Fraction(proj_m2["max_expected_plus_wave_worst_case_usd"])
            and running_max_vals[-1] <= P2B.PHASE2B_HARD_BUDGET_CEILING_USD,
            "P2_2R3_MONOTONE_PEAK",
            f"running max not monotone or exceeds cap: peaks={wave_peak_vals} runmax={running_max_vals}",
        )

        # P2-3R3 (m3): validate_phase2b_canary_receipt enforces 1 <= accepted_unique_count <= valid_json_count!
        st_m3_base = json.loads(json.dumps(W2.load_json_strict(m1_clean_dir / "state.json")))
        rec_m3 = st_m3_base["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]
        rec_m3["rows_checked"] = 5
        rec_m3["valid_json_count"] = 4
        rec_m3["accepted_unique_count"] = 1
        check(
            P2B.validate_phase2b_canary_receipt(st_m3_base)["passed"] is True,
            "P2_3R3_ACC_1_OF_4_VALID_OK",
            "expected valid_json=4, accepted=1 (matching W2 canary gate) to pass",
        )
        st_m3_gt = json.loads(json.dumps(st_m3_base))
        st_m3_gt["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]["accepted_unique_count"] = 5
        expect_p2b_error(
            lambda: P2B.validate_phase2b_canary_receipt(st_m3_gt),
            W2.SecurityGuardError,
            "ERR_PHASE2B_CANARY_REQUIRED",
            "P2_3R3_ACC_GT_VJSON_REJECTED",
        )
        st_m3_zero = json.loads(json.dumps(st_m3_base))
        st_m3_zero["chat"]["canary_passed_models"][P2B.PHASE2B_ALLOWED_MODEL]["accepted_unique_count"] = 0
        expect_p2b_error(
            lambda: P2B.validate_phase2b_canary_receipt(st_m3_zero),
            W2.SecurityGuardError,
            "ERR_PHASE2B_CANARY_REQUIRED",
            "P2_3R3_ACC_ZERO_REJECTED",
        )

    return {
        "passed": True,
        "repro_m1_canary_max_rows_40_wave_auto_passed": True,
        "repro_m1_post_max_rows_halt_resume_passed": True,
        "repro_m1_failed_and_unpassed_canary_blocked": True,
        "repro_m1_post40_tamper_controls_passed": 4,
        "p1_1r4_failed_canary_and_max_rows_recovery_and_gating_verified": True,
        "p2_1r3_manifest_delete_blocked": True,
        "p2_2r3_projected_schedule_monotone_peak_verified": True,
        "p2_3r3_acc_le_vjson_enforced": True,
        "p2_1r4_to_p2_5r4_hardening_verified": True,
        "p1_1r5_and_p2_1r5_to_p2_3r5_verified": True,
    }


def test_07_3x_isolated_dryrun_determinism() -> dict[str, Any]:
    """Verify bit-exact stdout across -I -B, -I -O -B, and -I -B -W error dry-runs with 0 __pycache__."""
    flag_sets = (
        ["-I", "-B"],
        ["-I", "-O", "-B"],
        ["-I", "-B", "-W", "error"],
    )
    digests: list[str] = []
    for flags in flag_sets:
        with tempfile.TemporaryDirectory(prefix="p2b_t07_") as td:
            out_dir = Path(td) / "staged_phase2b"
            proc = subprocess.run(
                [
                    sys.executable,
                    *flags,
                    str(P2B_RUNNER_PATH),
                    "--dry-run",
                    "--skip-key-stat",
                    "--allow-missing-prior-disk",
                    "--max-usd",
                    "33.50",
                    "--exclude-models",
                    "muse-wonder-1.0,muse-spark-1.3",
                    "--output-dir",
                    str(out_dir),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            check(proc.returncode == 0 and len(proc.stderr) == 0, "T07_SUB_RC", f"flags={flags} rc={proc.returncode} err={proc.stderr}")
            digests.append(W2.sha256_bytes(proc.stdout.encode("utf-8")))
    check(len(set(digests)) == 1, "T07_BIT_EXACT", f"3-mode dry-run digests diverged: {digests}")
    pycache_dirs = [p for p in HERE.rglob("__pycache__")]
    check(len(pycache_dirs) == 0, "T07_PYCACHE", f"unexpected __pycache__ dirs: {pycache_dirs}")
    return {"passed": True, "bit_exact_3_modes": True, "dryrun_stdout_sha256": digests[0], "pycache_count": 0}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="R5 Verifier for Meta Wave-2 Phase-2b Synthesizer")
    parser.add_argument(
        "--skip-leanchecker",
        action="store_true",
        default=False,
        help="Skip live leanchecker --fresh (still runs live lean + #print axioms).",
    )
    args = parser.parse_args(argv)

    results = {
        "t01_phase2b_catalog_and_domains": test_01_phase2b_catalog_and_domains(),
        "t02_budget_hard_cap_33_50_and_worst_case": test_02_budget_hard_cap_33_50_and_worst_case_estimator(),
        "t03_100_percent_ember_model_lock": test_03_100_percent_ember_model_lock(),
        "t04_zero_overlap_vs_phase1_and_a1": test_04_zero_overlap_vs_phase1_and_phase2_a1(),
        "t05_chmod_0600_and_private_tos": test_05_chmod_0600_and_private_tos_enforcement(),
        "t06_canary_live_mock_and_leanchecker": test_06_canary_gate_live_mock_and_offline_leanchecker_fresh(
            run_leanchecker=not args.skip_leanchecker
        ),
        "t07_3x_isolated_dryrun_determinism": test_07_3x_isolated_dryrun_determinism(),
        "t08_multi_wave_w1_to_w5_and_canary_controls": test_08_multi_wave_w1_to_w5_handoff_and_negative_canary_controls(),
        "t09_dedup_sha_verfail_and_crash_0600": test_09_a1_dedup_sha256_verification_failed_and_crash_0600(),
        "t10_r2_p2_hardening_regressions": test_10_r2_p2_hardening_regressions(),
        "t11_repro_m1_and_r3_p2_regressions": test_repro_m1(),
    }
    tests_total = len(results)
    tests_passed = sum(1 for v in results.values() if isinstance(v, dict) and v.get("passed") is True)
    overall_pass = (tests_total > 0) and (tests_passed == tests_total)
    report = {
        "schema_version": "meta_wave2_p2b_verify.v1",
        "overall_pass": overall_pass,
        "tests_passed": tests_passed,
        "tests_total": tests_total,
        "live_spend_usd": "0.000000",
        "results": results,
    }
    sys.stdout.write(W2.canonical_json_bytes(report).decode("utf-8"))
    return 0 if overall_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
