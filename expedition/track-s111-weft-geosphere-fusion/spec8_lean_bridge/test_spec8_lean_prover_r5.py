#!/usr/bin/env python3
"""
R5 Verification Suite for `spec8_lean_prover_harness.py`
(`Weft 16 B Pi_{t0} Rollback` + `Track S117 Spec8 Woodbury` + `R12/R13b Live Lean 4.36.0 Oracle`).

Zero bare `assert`s, zero unseeded RNG, zero skipped tests, zero stdout bytes.
Runs cleanly under stock `/usr/bin/python3` across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import math
import os
from pathlib import Path
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from spec8_lean_prover_harness import (
    SPEC8_DIM,
    WEFT_PI_T0_BYTES_PER_SPINOR,
    Lean4R12SandboxOracle,
    Spec8BridgeError,
    Spec8HoloSphereEngine,
    cayley_su2,
    compute_state_bytes_saved,
    f32,
    pack_pi_t0_16b,
    quat_mul,
    quat_nr_polish,
    run_deterministic_preflight_receipt,
    run_live_lean_spec8_synthesis,
    scrubbed_r12_lean_env,
    static_r13b_prefilter,
    unpack_pi_t0_16b,
)


class TestSpec8LeanProverBridgeR5(unittest.TestCase):
    def test_woodbury_causal_spred_matches_naive_step_by_step_execution(self) -> None:
        # Verify Track S117 Spec8 causal multi-step Woodbury s_pred(tau) matches explicit
        # token-by-token S_t update S_{k+1} = gamma * S_k + eta * e_k * x_k^T to < 1e-5!
        eng = Spec8HoloSphereEngine(gamma=0.92, eta=0.07, seed=42)
        arena = eng.synthesize_spec8_branch_arena("WOODBURY_PARITY", [f"  t{i}" for i in range(8)], seed=7)
        b_sel = 3
        xt_b = arena["xt_8x8"][b_sel]
        sc_b = arena["sc_8x8"][b_sel]
        ek_b = arena["ek_8x8"][b_sel]

        # Run naive step-by-step recurrence S_0 = eng.s_prefix -> S_tau
        s_cur = [list(row) for row in eng.s_prefix]
        for tau in range(8):
            x_tau = [f32(float(xt_b[tau][j]) * sc_b[tau]) for j in range(SPEC8_DIM)]
            naive_pred = [
                sum(s_cur[r][j] * x_tau[j] for j in range(SPEC8_DIM)) for r in range(SPEC8_DIM)
            ]
            wb_pred = eng.causal_woodbury_s_pred(arena, b_sel, tau)
            max_diff = max(abs(a - b) for a, b in zip(naive_pred, wb_pred))
            self.assertLess(max_diff, 1e-5)

            # Advance S_cur for step tau -> tau + 1
            for r in range(SPEC8_DIM):
                er = ek_b[tau][r]
                for c in range(SPEC8_DIM):
                    s_cur[r][c] = eng.gamma * s_cur[r][c] + eng.eta * er * x_tau[c]

        # Also verify rank-wl commit matches naive S_8 after 8 steps!
        eng.commit_winning_branch(arena, b_win=b_sel, win_len=8)
        max_s_diff = max(
            abs(eng.s_prefix[r][c] - s_cur[r][c]) for r in range(SPEC8_DIM) for c in range(SPEC8_DIM)
        )
        self.assertLess(max_s_diff, 1e-5)

    def test_weft_16b_pi_t0_pack_rollback_bit_exact_and_kv_savings(self) -> None:
        u = quat_nr_polish(quat_mul(cayley_su2(0.12, -0.09, 0.07), (1.0, 0.0, 0.0, 0.0)))
        raw = pack_pi_t0_16b(u)
        self.assertEqual(len(raw), WEFT_PI_T0_BYTES_PER_SPINOR)
        self.assertEqual(unpack_pi_t0_16b(raw), u)
        self.assertAlmostEqual(math.sqrt(sum(c * c for c in u)), 1.0, places=5)

        eng = Spec8HoloSphereEngine(seed=99)
        ckpt = eng.checkpoint_16b()
        arena = eng.synthesize_spec8_branch_arena("RB_TEST", [f"  c{i}" for i in range(8)], seed=99)
        rb = eng.speculative_perturb_and_rollback_16b(ckpt, arena)
        self.assertEqual(rb["post_rollback_u_drift"], 0.0)
        self.assertEqual(rb["post_rollback_s_drift"], 0.0)
        self.assertTrue(rb["bit_exact_sha_restored"])
        self.assertEqual(rb["pi_t0_bytes_per_spinor"], 16)

        # Verify exact 12L d=512 FP16 KV-cache savings (48 MiB @ T=2048, 192 MiB @ T=8192)
        savings = compute_state_bytes_saved(n_layers=12, d_model=512, n_heads=8, seq_lens=(512, 2048, 8192))
        h2048 = savings["horizons"]["T_2048"]
        h8192 = savings["horizons"]["T_8192"]
        self.assertEqual(h2048["kv_cache_fp16_bytes"], 50_331_648)
        self.assertEqual(h8192["kv_cache_fp16_bytes"], 201_326_592)
        self.assertEqual(h2048["weft_pi_t0_spinor_bytes"], 16)
        self.assertEqual(h2048["weft_pi_t0_full_12l_bytes"], 12_288)
        self.assertGreater(h2048["compression_vs_spinor_x"], 3_000_000.0)
        self.assertGreater(h8192["compression_vs_full_12l_x"], 16_000.0)

        with self.assertRaises(Spec8BridgeError):
            unpack_pi_t0_16b(b"short")

    def test_r13b_static_filter_and_r12_hostile_lean_path_isolation(self) -> None:
        # 1. R13b trust-escape traps MUST be rejected statically
        bad_cases = [
            "theorem t : True := by sorry",
            "theorem t : True := by admit",
            "theorem t : 1 = 1 := by native_decide",
            "import Init\ntheorem t : True := trivial",
            "axiom evil : False",
            "unsafe def f : Nat := 0",
            "set_option warn.sorry false\ntheorem t : True := trivial",
            "theorem t : True := by dbg_trace 1; trivial",
        ]
        for bad in bad_cases:
            self.assertGreater(len(static_r13b_prefilter(bad)), 0)

        # Commented `sorry` inside /- ... -/ MUST be stripped cleanly (zero false positive!)
        clean_commented = "/- not a sorry -/\ntheorem ok : 1 + 1 = 2 := rfl\n"
        self.assertEqual(static_r13b_prefilter(clean_commented), [])

        # 2. R12 hostile LEAN_PATH poisoning test: env scrubber MUST drop LEAN_PATH / ELAN_* / LD_*
        with tempfile.TemporaryDirectory() as tmp:
            hostile_env = dict(os.environ)
            hostile_env["LEAN_PATH"] = tmp
            hostile_env["ELAN_HOME"] = tmp
            hostile_env["LD_PRELOAD"] = "/nonexistent.so"
            scrubbed = scrubbed_r12_lean_env(hostile_env)
            self.assertNotIn("LEAN_PATH", scrubbed)
            self.assertNotIn("ELAN_HOME", scrubbed)
            self.assertNotIn("LD_PRELOAD", scrubbed)

        # Even if parent process temporarily exports a bogus LEAN_PATH, live Lean oracle ignores it!
        old_lp = os.environ.get("LEAN_PATH")
        try:
            os.environ["LEAN_PATH"] = "/nonexistent_hostile_lean_path"
            oracle = Lean4R12SandboxOracle()
            self.assertNotIn("LEAN_PATH", oracle.env)
            ok_res = oracle.verify_branch_candidate(
                branch_idx=0,
                theorem_name="r12_sanity",
                theorem_decl=": 2 + 2 = 4",
                tactic_body="  rfl",
            )
            self.assertTrue(ok_res["accepted"])
            self.assertEqual(ok_res["axioms"], [])
            # Verify `by grind` is rejected live for pulling in Classical.choice!
            choice_res = oracle.verify_branch_candidate(
                branch_idx=1,
                theorem_name="r13b_choice_trap",
                theorem_decl="(w : Int) : (1 - w * w) * (1 - w * w) + (2 * w) * (2 * w) = (1 + w * w) * (1 + w * w)",
                tactic_body="  grind",
            )
            self.assertFalse(choice_res["accepted"])
            self.assertEqual(choice_res["stage"], "R13B_FORBIDDEN_AXIOM")
            self.assertIn("Classical.choice", choice_res["reason"])
        finally:
            if old_lp is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = old_lp

    def test_deterministic_preflight_receipt_and_live_lean_7_goal_synthesis(self) -> None:
        r1 = run_deterministic_preflight_receipt()
        r2 = run_deterministic_preflight_receipt()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertEqual(r1["status"], "PASS")

        live = run_live_lean_spec8_synthesis(include_timings=False)
        self.assertEqual(live["status"], "PASS")
        self.assertTrue(live["r12_lean_path_scrubbed"])
        self.assertEqual(live["goals_solved"], 7)
        self.assertEqual(live["goals_total"], 7)
        self.assertEqual(live["engine_commits"], 7)
        self.assertEqual(live["engine_rollbacks"], 1)
        self.assertEqual(live["total_branches_verified"], 64)  # 8 steps x 8 parallel branches
        self.assertGreater(live["total_r13b_static_blocked"], 0)
        self.assertGreater(live["total_classical_choice_blocked"], 0)
        self.assertTrue(live["all_reject_rollback_step"]["classical_choice_caught_on_grind"])
        self.assertEqual(live["all_reject_rollback_step"]["rollback"]["post_rollback_u_drift"], 0.0)
        self.assertEqual(live["all_reject_rollback_step"]["rollback"]["post_rollback_s_drift"], 0.0)
        for gr in live["goal_receipts"]:
            for ax in gr["winning_axioms"]:
                self.assertIn(ax, ("propext", "Quot.sound"))


if __name__ == "__main__":
    unittest.main()
