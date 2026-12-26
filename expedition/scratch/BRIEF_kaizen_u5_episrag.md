# Tier-A Specialist Burst Brief: `@kaizen-core` — `U-5` (`EXP-EPISRAG-ORTH-GALE-SHAPLEY-RERANK`)

## Constraints
- You are persistent Tier-A `@kaizen-core` (`profiles/kaizen-core.md`). Work directly from `T^0` primary files (`0` summary-of-summary).
- **HOST RAM GUARD (`MemAvailable ~3.9 GiB`):** Keep RAM `<1.5 GiB` (pure CPU exact-$\mathbb{Q}$ / NumPy / SQLite; ZERO local neural model loads — `U-5` is explicitly zero-neural!).
- **SOP-23 (3rd-party PR Gate):** Stage any `energy-based-model/ems` opt-in `detailed_balance: bool = False` persistent-HMC + Schur-stitching patch locally under `$HOME/Projects/expedition/scratch/ems_optin_hmc_patch/` ONLY — DO NOT push or open any 3rd-party PR!
- **No `PYCACHE` (`PYTHONDONTWRITEBYTECODE=1`)**, `3x -I/-O/-W` clean, `0` bare `assert`s in core code/oracles.

## Mission (`U-5`, `EV/cost = 18/1`)
1. Inspect `$HOME/Projects/expedition/tools/portal_ingest_interpose.py`, `tools/caelis_interpose.py`, `epistemic_rag.sqlite` schema, `cartography/UNLOCK_FRONTIER.md` §48 (`U-5`), and `scratch/FINDINGS_KAIZEN_C15_DEC08.md` (`CONV-C15-01` single-pass WAL ingest).
2. Implement and benchmark the **strictly inductive zero-neural `epistemic_rag.sqlite` upgrade** (ZERO closed-corpus hash/transductive leakage!):
   - Inductive orthogonal projection $\Pi_{W^\perp}$ (removing top corpus-mean/hub background modes estimated strictly on training/reference split, never on test queries).
   - Vande Vate (`9/9` fractional-stable) symmetric Gale–Shapley reranker + inverse-tail weighting + prompt-conditioned `Caelis` $S^{d-1}$ Gram metric.
   - Evaluate strictly out-of-sample against **`B=1000` matched permutation nulls** (Holm-corrected `m/(B+1)` floor per `K-10`, quotient-safe per `SOP-25`) on real held-out portal-interposition pairs from `epistemic_rag.sqlite`.
   - **Preregistered Kill Gate:** Promote ONLY if Recall@5 gain `>= +3 pp` at `p < 0.05` (`B=1000` null) while defeating PRH Fig. 4 (`0/27`) & `SEAM-07` hub-collapse; if falsified or partial, report honest Law-4 verdict & minimal obstruction without fudging!
3. Also verify cleanly (exact-$\mathbb{Q}$ + CPU micro-test) the backward-compatible opt-in `detailed_balance: bool = False` persistent-HMC + Schur stitching patch for `energy-based-model/ems` (keeping default behavior 100% unchanged per `arXiv:2612.07853` App. L964), staged locally under `$HOME/Projects/expedition/scratch/ems_optin_hmc_patch/`.
4. Run `3x` Python matrix (`-I -B`, `-I -O -B`, `-I -B -W error`), `scripts/epistemic_health_check.py`, `scripts/crystal_formula_check.py`, and `aletheia audit-check` on modified/created files.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U5_EPISRAG_DEC08.md` (`<=30L`: exact claims, formulas, Recall@5 & `p`-value vs `B=1000` null, `EMS` patch verification, `sha256`), patch `cartography/crystals/kaizen-core.md` if new verified invariants land, post `[done]` (`<=8L`, `<=1,500 B`) on the board, and park back on `swarm_wait`.
