#!/usr/bin/env python3
"""Offline CPU calibration for SchmittProofLoopStabilizer (bi0#5 Family 7)."""
from __future__ import annotations

import json
import re
from pathlib import Path
from tokenizers import Tokenizer


def schmitt_step_int(theta_low: int, theta_high: int, latched: bool, val: int) -> bool:
    if latched:
        return val >= theta_low
    return val >= theta_high


def detect_tactic_loop_ref(text: str) -> bool:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("--")]
    if len(lines) >= 4:
        run = 1
        for i in range(1, len(lines)):
            if lines[i] == lines[i - 1] and len(lines[i]) >= 4:
                run += 1
                if run >= 3:
                    return True
            else:
                run = 1
        for period in (2, 3):
            if len(lines) >= 3 * period:
                for i in range(0, len(lines) - 3 * period + 1):
                    pat = lines[i : i + period]
                    if lines[i + period : i + 2 * period] == pat and lines[i + 2 * period : i + 3 * period] == pat:
                        if sum(len(x) for x in pat) >= 8:
                            return True
    if re.search(r"(.{6,60}?)\1{3,}", text):
        return True
    return False


class SchmittSim:
    def __init__(
        self,
        *,
        theta_low: int,
        theta_high: int,
        v_max: int = 32,
        step_up: int = 2,
        step_down: int = 1,
        min_period: int = 3,
        max_period: int = 64,
        min_match: int = 8,
        require_full_period: bool = True,
    ) -> None:
        self.theta_low = theta_low
        self.theta_high = theta_high
        self.v_max = v_max
        self.step_up = step_up
        self.step_down = step_down
        self.min_period = min_period
        self.max_period = max_period
        self.min_match = min_match
        self.require_full_period = require_full_period
        self.tokens: list[int] = []
        self.pressure: int = 0
        self.latched: bool = False
        self.ever_latched: bool = False
        self.first_latch_pos: int = -1
        self.max_pressure: int = 0

    def _active_periods(self) -> list[int]:
        toks = self.tokens
        n = len(toks)
        if n < self.min_period * 2:
            return []
        max_p = min(self.max_period, n // 2)
        hits: list[int] = []
        for p in range(self.min_period, max_p + 1):
            req = max(p, self.min_match) if self.require_full_period else min(p, self.min_match)
            if n < p + req:
                continue
            # Check trailing req tokens match tokens shifted left by p
            ok = True
            for k in range(1, req + 1):
                if toks[n - k] != toks[n - k - p]:
                    ok = False
                    break
            if ok:
                hits.append(p)
        return hits

    def step(self, tok: int) -> bool:
        self.tokens.append(int(tok))
        periods = self._active_periods()
        if periods:
            self.pressure = min(self.v_max, self.pressure + self.step_up)
        else:
            self.pressure = max(0, self.pressure - self.step_down)
        if self.pressure > self.max_pressure:
            self.max_pressure = self.pressure
        self.latched = schmitt_step_int(self.theta_low, self.theta_high, self.latched, self.pressure)
        if self.latched and not self.ever_latched:
            self.ever_latched = True
            self.first_latch_pos = len(self.tokens)
        return self.latched


def main() -> None:
    tok = Tokenizer.from_file("[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGoedel-V3/tokenizer.json")
    data_dir = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi60d_goedel_receipts/data_pkg")

    # 1. Healthy gold proofs (224 total)
    healthy: list[tuple[str, list[int]]] = []
    for fname in ("test_ppl_96.jsonl", "cal_train_128.jsonl"):
        for line in (data_dir / fname).read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            txt = f"{r['statement_signature']} := by\n{r['proof_body']}"
            healthy.append((r["record_id"], tok.encode(txt).ids))

    # 2. V3 p1..p6 outputs
    telem = json.loads(Path("[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGoedel-V3/cloud_build_telemetry.json").read_text())
    v3_prompts = [(x["id"], tok.encode(x["output_text"]).ids, x["output_text"]) for x in telem["lean_prompts_final"]]
    teacher_prompts = [(x["id"], tok.encode(x["output_text"]).ids, x["output_text"]) for x in telem["lean_prompts_teacher"]]

    # 3. Real Arm0 generated candidates
    cand_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi60d_goedel_receipts/receipts_d1d2/candidates_Arm0_BF16_base.jsonl")
    arm0_loops: list[tuple[str, list[int]]] = []
    arm0_nonloops: list[tuple[str, list[int]]] = []
    for line in cand_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        txt = r["raw_text"]
        ids = tok.encode(txt).ids
        sid = r.get("sample_idx", r.get("sample", r.get("k_idx", 0)))
        if detect_tactic_loop_ref(txt):
            arm0_loops.append((f"{r['record_id']}_s{sid}", ids))
        else:
            arm0_nonloops.append((f"{r['record_id']}_s{sid}", ids))

    print(f"Loaded: healthy={len(healthy)}, arm0_loops={len(arm0_loops)}, arm0_nonloops={len(arm0_nonloops)}")

    # Grid search clean integer configs
    configs = [
        # (min_match, require_full, step_up, step_down, theta_low, theta_high)
        (8, True, 2, 1, 2, 6),
        (8, True, 2, 1, 2, 8),
        (8, True, 2, 1, 4, 10),
        (10, True, 2, 1, 2, 6),
        (10, True, 2, 1, 4, 8),
        (10, True, 2, 1, 4, 10),
        (12, True, 2, 1, 2, 6),
        (12, True, 2, 1, 4, 8),
        (12, False, 2, 1, 4, 10),
        (12, False, 2, 1, 6, 14),
        (14, False, 2, 1, 4, 10),
        (14, False, 2, 1, 6, 12),
        (16, False, 2, 1, 4, 10),
    ]
    print(f"{'cfg':<32} {'gold_FP':>9} {'nonloop_FP':>11} {'loop_TP':>10} {'v3_p1':>6} {'v3_p234':>8} {'tch_FP':>7}")
    for min_m, req_full, su, sd, tl, th in configs:
        def run_set(items):
            hits = 0
            for _, ids in items:
                sim = SchmittSim(theta_low=tl, theta_high=th, step_up=su, step_down=sd, min_match=min_m, require_full_period=req_full)
                for tid in ids:
                    sim.step(tid)
                if sim.ever_latched:
                    hits += 1
            return hits

        g_fp = run_set(healthy)
        nl_fp = run_set(arm0_nonloops)
        l_tp = run_set(arm0_loops)
        p1_hit = run_set([(v3_prompts[0][0], v3_prompts[0][1])])
        p234_fp = run_set([(x[0], x[1]) for x in v3_prompts[1:4]])
        t_fp = run_set([(x[0], x[1]) for x in teacher_prompts[1:5]])
        label = f"m={min_m},full={int(req_full)},{su}/{sd},{tl}/{th}"
        print(f"{label:<32} {g_fp:>3}/{len(healthy):<5} {nl_fp:>4}/{len(arm0_nonloops):<6} {l_tp:>3}/{len(arm0_loops):<6} {p1_hit:>6} {p234_fp:>4}/3   {t_fp:>3}/4")

    # Inspect which gold proofs latched at (12, True, 2, 1, 2, 6) or (12, True, 2, 1, 4, 8)
    print("\n--- Inspecting any gold FP at m=12,full=1,2/1,4/8 ---")
    for rid, ids in healthy:
        sim = SchmittSim(theta_low=4, theta_high=8, step_up=2, step_down=1, min_match=12, require_full_period=True)
        for tid in ids:
            sim.step(tid)
        if sim.ever_latched:
            print(f"  gold FP: {rid} len={len(ids)} first_latch={sim.first_latch_pos} max_p={sim.max_pressure}")

    print("\n--- Inspecting missed arm0_loops at m=12,full=1,2/1,4/8 ---")
    for rid, ids in arm0_loops:
        sim = SchmittSim(theta_low=4, theta_high=8, step_up=2, step_down=1, min_match=12, require_full_period=True)
        for tid in ids:
            sim.step(tid)
        if not sim.ever_latched:
            print(f"  missed loop: {rid} len={len(ids)} max_p={sim.max_pressure}")


if __name__ == "__main__":
    main()
