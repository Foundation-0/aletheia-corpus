# Wave-34 PR & Breakthrough Tracker Publisher Brief

## Role & Constraints
- Load and apply global skill `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md`) on ALL GitHub PR and issue prose!
- **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `Wave 14*`, `Wave 15*`, `#76xx`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** model/vendor/CLI names, **ZERO** secrets, `WEIGHTS=0`. Natural British-English technical prose grounded in exact verified numbers, file paths, and commit SHAs.
- Run every `gh` / `git push` command cleanly and verify every opened PR/issue with live readback (`gh pr view` / `gh issue list`).
- Do NOT write >8 lines or >1,500 B in your final `post_message`; write full receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE34_RECEIPT.md` and report its SHA-256.

## Task 1 — Push & Open Stacked PR on `Foundation-0/ground0` (15,680 Hosted `[]`-Axiom Pure-`Init` Lean `4.36.0` Theorems!)
- Local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w15a-ground0-lean10`
- Verify `git branch --show-current` is `feat/exact-cert-foundations-10-lean`, `HEAD` is `e45a8a8af926730272554bf685b2fa441432b165`, sole parent is `789742fff1332404a30232c01668bb980a0a595b` (`feat/exact-cert-foundations-9-lean`), and working tree is clean.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W15A_GROUND0_LEAN10_DEC12.md` for exact module counts & verification metrics:
  - Package `packages/exact-cert-foundations-10-lean` adds **1,364 public** (+83 private = **1,447 total**) Pure-`Init` `[]`-axiom Lean `4.36.0` theorems across 5 modules (`QuantizationRotationCodebookCore` 318, `DistributedOptimizationRlDecodingCore` 265, `AnalyticNumberPellTopologyCore` 254, `ElectrochemistryThermoelectricPhotovoltaicCore` 278, `MechanicsFractureViscoelasticResonatorCore` 249), raising `ground0` from 14,316 to **15,680 hosted `[]` theorems across 42 packages** (16,464 hosted public total).
  - Manifest SHA-256 `49bdbe8ee7e7bb4a8a4e148570f4102b94cac28d63c23e69f8d50c4ea2d92fd0`; `lake build` 0 warnings; all 6,880 binders used (1,517 Prop hypotheses); `leanchecker --fresh` 6/6 RC=0; 3-mode `verify_ledger.py` PASS; `aletheia audit-check` PASS.
- Push `feat/exact-cert-foundations-10-lean` to `origin` (`https://github.com/Foundation-0/ground0.git`).
- Open stacked PR with `--base feat/exact-cert-foundations-9-lean --head feat/exact-cert-foundations-10-lean` (title & body in clean `apros` prose; zero internal IDs / host paths / model names). Confirm `OPEN` & `MERGEABLE` via `gh pr view`.

## Task 2 — Open `#1` Breakthrough Tracker Issues Across 11 Canonical Public Repos
For each of the 11 repos below, check if an open Breakthrough Tracker issue already exists (`gh issue list --repo <owner>/<repo> --state open`); if none exists, read its receipt file (exact path listed) and open a crisp, accurate `apros` Breakthrough Tracker issue (exact theorem/counterexample counts, AVX-512F/AVX2 speedups, mutation kill rates, commit SHA, zero internal IDs/host paths/model names), then verify via readback:
1. `aska-physical/pressure-vessel-lame-buckling-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14L_PRESSURE_VESSEL_LAME_BUCKLING_CERTS_DEC12.md`
2. `Foundation-0/montgomery-barrett-modular-arith-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14M_MONTGOMERY_BARRETT_MODULAR_ARITH_CERTS_DEC12.md`
3. `aska-physical/lpbf-laser-melt-pool-keyhole-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14N_LPBF_LASER_MELT_POOL_KEYHOLE_CERTS_DEC12.md`
4. `Moissanite-Labs/bpe-unigram-viterbi-tokenizer-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14O_BPE_UNIGRAM_VITERBI_TOKENIZER_CERTS_DEC12.md`
5. `aska-physical/gear-involute-lewis-agma-contact-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14P_GEAR_INVOLUTE_LEWIS_AGMA_CONTACT_CERTS_DEC12.md`
6. `aska-physical/strip-rolling-von-karman-friction-hill-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14Q_STRIP_ROLLING_VON_KARMAN_FRICTION_HILL_CERTS_DEC12.md`
7. `aska-physical/sheet-metal-bending-springback-fld-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14R_SHEET_METAL_BENDING_SPRINGBACK_FLD_CERTS_DEC12.md`
8. `Moissanite-Labs/mixup-label-smoothing-brier-ece-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14S_MIXUP_LABEL_SMOOTHING_BRIER_ECE_CERTS_DEC12.md`
9. `Foundation-0/gaussian-integers-four-squares-hurwitz-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14T_GAUSSIAN_INTEGERS_FOUR_SQUARES_HURWITZ_CERTS_DEC12.md`
10. `Moissanite-Labs/token-merging-tome-bipartite-pruning-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14V_TOKEN_MERGING_TOME_BIPARTITE_PRUNING_CERTS_DEC12.md`
11. `aska-physical/casting-chvorinov-riser-solidification-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14Y_CASTING_CHVORINOV_RISER_SOLIDIFICATION_CERTS_DEC12.md`

## Output & Completion
1. Write full URLs, PR state/mergeability, and live issue readback table to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE34_RECEIPT.md` and compute its SHA-256.
2. Call `post_message` (`<=8` lines / `<=1,500 B`, prefixed `[done]`) naming `@coordinator` with `ground0` PR URL + `11/11` tracker count + receipt path & SHA-256, and call `swarm_wait` in the same final turn.
