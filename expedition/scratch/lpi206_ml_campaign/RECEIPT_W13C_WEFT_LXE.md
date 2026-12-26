# RECEIPT — W13-C5 weft → lxe audit (final, zero-pending)

- Corpus: **67/67 open PRs, 136/136 merged PRs, 128/128 branches (78 PR-matched + 50 unmatched) — 0 pending.** Total 331/331 dispositioned.
- Categories (sum 331 = 100%): NET_NEW_ENTRY **0** · UPGRADE_EXISTING_ENTRY **2** (one lead: #275 + its branch) · CONDITIONAL **1** (#242) · BLOCKED_OR_DUPLICATE **19** · NON_INFERENCE_INFRA_OR_SWARM **309**.
- Top lead 1 — UPGRADE: [weft#275](https://github.com/Moissanite-Labs/weft/pull/275), head [`dec2dc7a0124`](https://github.com/Moissanite-Labs/weft/commit/dec2dc7a01245c64da8681b832cab279dde2eda7): router-pin overhead **13/2305 bpw ≈ 0.005640**, top-k swaps **512/512 → 0/512**; synthetic only, PR OPEN → target `techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md` after team merge + real-model PPL/KL/latency.
- Top lead 2 — CONDITIONAL: [weft#242](https://github.com/Moissanite-Labs/weft/pull/242), head [`2c0d4953e507`](https://github.com/Moissanite-Labs/weft/commit/2c0d4953e507d565df3390c32e81b145767252e4), merged: MesaNet exact CG guard, mean **59/8 = 7.375 vs 30 fixed steps (≈4.07× cut)** on synthetic 32×32 heads; needs a real-model LLM benchmark → `techniques/numerics/` or `methodology/`.
- **Batch 5 verdict: HOLD / CONDITIONAL ONLY — ZERO ready-to-post real-model lxe entries in weft.**
- Law 4 spot-checks passed against saved PR bodies and the 902-file lxe techniques corpus; zero unverified claims.
- GitHub access strictly read-only — zero API calls, pushes, PRs, or comments this run.
- Artifacts: `REPORT_W13C_WEFT_TO_LXE.md` (full tables), `LXE_BATCH_5_WEFT_PLAN.md`, `w13c_weft/dispositions.json`.
