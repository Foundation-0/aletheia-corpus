# `lxe/inference-optimization` Batch 5 — weft merge-and-post plan (FINAL)

**Verdict: HOLD / CONDITIONAL ONLY — ZERO ready-to-post real-model lxe entries in weft.**
Full audit: `REPORT_W13C_WEFT_TO_LXE.md`. Corpus: 67/67 open PRs, 136/136 merged PRs, 128/128 branches, **0 pending**. Categories: NET_NEW 0, UPGRADE 2 (one lead, #275 + its branch), CONDITIONAL 1 (#242), BLOCKED_OR_DUPLICATE 19, NON_INFERENCE_INFRA_OR_SWARM 309.

## Clean Batch 5 rows for Raz's team

**None.** No row is ready to merge-and-post: every inference-adjacent lead is either synthetic-only or not yet merged.

## Conditional leads (what unlocks them)

| Lead | Class | Target lxe file | Blocker | Unlock requirement |
|---|---|---|---|---|
| [weft#275](https://github.com/Moissanite-Labs/weft/pull/275), head [`dec2dc7a0124`](https://github.com/Moissanite-Labs/weft/commit/dec2dc7a01245c64da8681b832cab279dde2eda7), branch `feat/moe-router-pinning-leverage-bound` | `UPGRADE_EXISTING_ENTRY` | `techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md` | PR still OPEN; evidence is synthetic (256-expert top-8 constructed tasks) | (1) Raz's team reviews and merges #275; (2) real-model PPL/KL/latency validation of the router-pinning bound before citing 0.005640 bpw / 512→0 swap cliff as a serving result. |
| [weft#242](https://github.com/Moissanite-Labs/weft/pull/242), head [`2c0d4953e507`](https://github.com/Moissanite-Labs/weft/commit/2c0d4953e507d565df3390c32e81b145767252e4), merged 2026-11-30T00:53:43Z | `CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH` | `techniques/numerics/` or `techniques/methodology/` | Synthetic 32×32 MesaNet CG study (mean 59/8 = 7.375 vs 30 fixed steps, ≈4.07× step cut); no LLM benchmark | A real-model LLM benchmark (PPL/latency/GPU) showing the guard/stopping helps actual inference. Follow-ons #309/#403 are hardening only — no separate entry. |

## Team checklist

- [ ] Raz's team reviews weft#275; merge only if the synthetic leverage-bound study is wanted as a quant-calibration reference (keep the synthetic caveat in the lxe prose).
- [ ] Do **not** post any Batch 5 lxe PR until a real-model benchmark unlocks #242 or #275.
- [ ] On PI authorization only: draft independent CC0 prose, update source metadata, run `node scripts/link-references.mjs`, `npm test`, `npm run build` from `browser/`.
- [ ] No GitHub action was taken by this audit (strictly read-only).
