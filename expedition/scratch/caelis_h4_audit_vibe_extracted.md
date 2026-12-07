I'll audit all the files. Let me read them in parallel.

---

All seven files read in full. I verified the Cayley-Menger algebra term-by-term against the exact 3×3 Gram determinant, traced the guard/receipt/export control flow, and checked kill-gate key parity between `evaluate_kill_gates`, the `eval_report` structure, and `prereg_caelis_v1.json`.

Findings:

**P0** — none. Profile guard fails closed on CLI/env/live profile; pre/post fail-closed slot checks sit in try/finally with receipt flush; worst-case spend L4 $0.20 / H200 $1.135 ≤ $2.50 at 900s cap; export path refuses any `expedition/` component; B2 allowlist and non-Claude H4 receipt binding are enforced; NVML summary refuses to fabricate on empty samples; pynvml init/shutdown is guarded.

**P1** — none.

**P2**
- `train_caelis_modal.py:295-330` (`evaluate_kill_gates`): K2 in `prereg_caelis_v1.json:44-52` also requires Lean 4.36.0 pure-init verification (0 axioms, 0 warnings, fresh leanchecker rc=0), but the evaluator only checks `fp32_max_orbit_drift`. The Lean half of K2 is silently unenforced in the live pipeline.

**P3**
- `train_caelis_modal.py:585-600` + `:640-700`: full schedule (27 arm runs × 45 epochs + ~55-epoch unified run + 384 B2 forwards) plausibly exceeds the 900s Modal timeout on L4, which would end the run as a timeout kill rather than a completed eval. Spend safety is unaffected (hard cap holds, receipt still flushes), but the timeout may be too tight for a completed pass.
- `train_caelis_modal.py:565-573`: `slot_pre = check_modal_slot_idle(...)` sits before the `try/finally`, so a pre-run slot-check failure exits without writing `MODAL_SPEND_RECEIPT.json`. Cosmetic gap in the crash-proof guarantee.
- `caelis/benchmarks.py:176-180`: E1 train/OOD pool split (`pool[:half]` vs `pool[half:]`) only applies when `len(pool) >= 40`; smaller pools share the same canonical tables across train and OOD (gauge differs, object identity does not). Pools 0/2 appear to exceed 40 from 12 seeds × 24 conjugations, so likely benign.
- `train_caelis_modal.py` docstring says NVML polling `<= 0.05s`; code uses 0.02s (prereg max 0.1s) — doc only, no impact.

Cayley-Menger factored contraction verified exact: `p_det = (1−g_ij²)·m_plain + 2·g_ij·m_g1 − m_g2_l − m_g2_r` with `m_g1 = (1/L)Σ_k g_ik g_kj a_ik b_kj` reproduces `det G = 1 + 2g_ij g_ik g_kj − g_ij² − g_ik² − g_kj²` term-for-term (`modeling_caelis.py:318-330`). Tests use `unittest` asserts exclusively, including real failure paths (forbidden profile/model/budget/export-dir/Claude-reviewer).

VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)