# Brief: `hbri-steelman-r2` — Rebuild `HBRI` Stage-1 Verifier & Report Closing All R1 Defects (`2 P0 + 5 P1`) (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO heavy PyTorch/GPU loads, DO NOT touch shared `operator_cards.json`/`frontier_portals.md`).

## Audit Report to Close Honestly (`Laws 2, 3, 4, 5`)
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_STAGE1_R1_DEC05.md` (`sha256:d7eb1dd628e1c9153ad6fa2e53fc4d03ee4155b2d3b11905adaa0ce8f7eddbfe`) in `<=120L` slices.
- Every single `P0` and `P1` caught by the blinded audit MUST be closed cleanly with **ZERO planted oracles, ZERO circular witnesses, ZERO tautological baselines**. If removing a planted oracle reveals a genuine mathematical narrowing or failure boundary, **record that sharpening honestly (`Law 4`)**!

## Required Closures (`2 P0 + 5 P1`)
1. **`P0-1` (True `A_r2 A_r1` 2-Hop CSR + Disjoint Dark-Memory Queries):**
   - Replace the identical `gamma_test[:,idx]` / `indices_r1` self-check with genuine sparse CSR adjacency composition (`A_r2 @ A_r1` over distinct relation tables `R1`, `R2`, with non-trivial multi-hop branching & distractors!) and genuinely disjoint 1-hop, 2-hop, and held-out dark-memory query matrices.
2. **`P0-2` (True Balanced $\Sigma_{B,r}^{1/2} U^\star V^{\star\top} \Sigma_{G,r}^{-1/2}$ Without Planted Oracle):**
   - Implement the EXACT claimed operator $T_{\text{HBRI}}$ with genuine Gram/covariance whitening $\Sigma_{G,r}^{-1/2}$, target re-coloring $\Sigma_{B,r}^{1/2}$, and data-estimated read/write subspaces (from observable anchor responses / empirical cross-covariance, ZERO planted `q_b[:,:3]` cheat!). Use exact `Fraction` Cholesky/Gram-Schmidt/symmetric-square-root (or exact rational/certified-precision rationalized singular subspaces where exact rational square roots exist, verified by exact residual check `M @ M == Sigma`!).
3. **`P1-1` (Honest `T2` Permutation Null, Genuine `mKNN`/`PCA-3` Computation, Non-Gauge Seeds):**
   - Actually compute `cross_shuf` from permuted anchor pairings (never discard for random `r_shuf`!), compute real mutual-$k$NN & PCA-3 scores (never hard-zero `q_mknn`!), and evaluate across genuinely non-gauge-equivalent random seeds (varying spectra, aspect ratios, noise/spike ratios).
4. **`P1-2` (Non-Orthogonal Multi-Entity CSR Edit Leakage Test):**
   - Test editing `k` distinct facts in a non-orthogonal (dense-superposition / correlated-entity) model vs sparse CSR + `HBRI` across ALL unedited entities (never repeating 1 read 8x or relying on orthogonal `e_0 . e_k == 0`!). Quantify exact collateral drift on unedited entities for dense weight edit vs CSR-`HBRI`.
5. **`P1-3` (Real `VecMap` / Iterative Procrustes & Classical CCA Baselines):**
   - Include genuine classical CCA AND iterative whitened Procrustes (`VecMap`-style) baselines in `T3` & Gate 2 alongside naive LS and derivative Plato's Key! Honestly report exact margins where `HBRI` matches CCA/VecMap vs where `HBRI` + CSR quotient strictly separates from dense baselines (e.g., 2-hop composition, Zipf skew + exact zero-collateral fact edits, zero-donor CSR transfer).
6. **`P1-4` (True Dimension-Bottleneck `d_B < d_A` Holonomy in `T4`):**
   - Replace the trivial `GL(2)` `Z_C Z_A^{-1}` check with genuine rank/dimension-bottleneck holonomy ($d_B < d_A$ and non-commuting subspace projections $A \to B \to C \to A$) comparing pairwise Plato's Key loops vs Hub-factored `HBRI` (honestly noting exact conditions under which hub holonomy vanishes vs persists when $r_{\text{hub}} < r_{\text{true}}$!).
7. **`P1-5` (Honest `N0`/`N1`/`N2` Novelty & Prior-Art Decomposition):**
   - Clearly tag in `PORTAL_PLATOS_KEY_REPORT.md` and `CARDS_PORTAL_PLATOS_KEY.json`:
     - **`N0`:** Classical balanced truncation (Moore 1981), CCA (Hotelling 1936), whitened Procrustes / VecMap (Artetxe et al. 2018), Platonic Representation Hypothesis / Plato's Key / Hebbian MLPs.
     - **`N1`/`N2`:** Exact structural unification of dense cross-model linear keys & sparse CSR entity-quotient knowledge graphs + Zero-Donor CSR -> `HBRI` -> 1-Slot Placeholder Bus for quantized `8 GiB` Open Knowledge Models + exact phase-boundary/holonomy obstructions.
8. **Verification Gates (`$0`, `5x -I`):**
   - Run `verify_platos_key_generator.py` **`5x -I`** (`3x -I -B`, `-I -O -B`, `-I -B -W error`) confirming bit-exact SHA-256, `0` floats/divisions/bare `assert`s, domain-valid R5 negative controls catching EVERY single one of `P0-1..2` & `P1-1..4`!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/platos_key_probe --safety-scan` + on `PORTAL_PLATOS_KEY_REPORT.md`.
   - Update `scratch/platos_key_probe/STAGE1_RECEIPT.md`, `scratch/PORTAL_PLATOS_KEY_REPORT.md`, and `scratch/CARDS_PORTAL_PLATOS_KEY.json` with exact R1 Closure Table + new SHA-256s.
   - **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
