# Wave-31 PR & Breakthrough Tracker Publisher Brief

## Role & Constraints
- Load and apply global skill `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md`) on ALL GitHub PR and issue prose!
- **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `Wave 14A`, `#76xx`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** model/vendor/CLI names, **ZERO** secrets, `WEIGHTS=0`. Natural British-English technical prose grounded in exact verified numbers, file paths, and commit SHAs.
- Run every `gh` / `git push` command cleanly and verify every opened PR/issue with live readback (`gh pr view` / `gh issue list`).
- Do NOT write >8 lines or >1,500 B in your final `post_message`; write full receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE31_RECEIPT.md` and report its SHA-256.

## Task 1 — Push & Open Stacked PR on `Foundation-0/ground0` (14,316 Hosted `[]`-Axiom Pure-`Init` Lean `4.36.0` Theorems!)
- Local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w14a-ground0-lean9`
- Verify `git branch --show-current` is `feat/exact-cert-foundations-9-lean`, `HEAD` is `789742fff1332404a30232c01668bb980a0a595b`, sole parent is `9fcdf8861a215e24bc732d11538f9a4011606ed5` (`feat/exact-cert-foundations-8-lean`), and working tree is clean.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14A_GROUND0_LEAN9_DEC12.md` for exact module counts & verification metrics:
  - Package `packages/exact-cert-foundations-9-lean` adds **1,262 public** (+54 private = **1,316 total**) Pure-`Init` `[]`-axiom Lean `4.36.0` theorems across 5 modules (`MixedPrecisionBitnetQloraCore` 299, `MuonShampooDiffusionCore` 252, `CoxeterDiracBellBernoulliCore` 235, `LaplaceIsingProjectiveSturmCore` 243, `ManufacturingMaterialsEngineeringCore` 233), raising `ground0` from 13,054 to **14,316 hosted `[]` theorems across 41 packages** (15,100 hosted public total).
  - Manifest SHA-256 `8d43bcd0880673b460ade216c2368b5001fb3d510ebc9b1994370e561e8b6fb1`; `lake build` 0 warnings; 585/585 `Prop` binders used; `leanchecker --fresh` 6/6 RC=0; 3-mode `verify_ledger.py` PASS; `aletheia audit-check` PASS.
- Push `feat/exact-cert-foundations-9-lean` to `origin` (`https://github.com/Foundation-0/ground0.git`).
- Open stacked PR with `--base feat/exact-cert-foundations-8-lean --head feat/exact-cert-foundations-9-lean` (title & body in clean `apros` prose; zero internal IDs / host paths / model names). Confirm `OPEN` & `MERGEABLE` via `gh pr view`.

## Task 2 — Open `#1` Breakthrough Tracker Issues Across 12 Canonical Public Repos
For each of the 12 repos below, check if an open Breakthrough Tracker issue already exists (`gh issue list --repo <owner>/<repo> --state open`); if none exists, read its receipt file (exact path listed) and open a crisp, accurate `apros` Breakthrough Tracker issue (exact theorem/counterexample counts, AVX-512F/AVX2 speedups, mutation kill rates, commit SHA, zero internal IDs/host paths/model names), then verify via readback:
1. `aska-physical/metallurgy-eutectic-lever-ttt-phase-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12Z_METALLURGY_EUTECTIC_LEVER_TTT_PHASE_CERTS_DEC11.md`
2. `aska-physical/cnc-machining-chatter-stability-lobe-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13B_CNC_MACHINING_CHATTER_STABILITY_LOBE_CERTS_DEC11.md`
3. `Moissanite-Labs/qlora-nf4-double-quant-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13C_QLORA_NF4_DOUBLE_QUANT_CERTS_DEC11.md`
4. `Moissanite-Labs/zero-fsdp-sharded-optimizer-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13D_ZERO_FSDP_SHARDED_OPTIMIZER_CERTS_DEC11.md`
5. `Moissanite-Labs/contrastive-infonce-alignment-uniformity-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13E_CONTRASTIVE_INFONCE_ALIGNMENT_UNIFORMITY_CERTS_DEC11.md`
6. `aska-physical/battery-electrochemistry-butler-volmer-sei-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13F_BATTERY_ELECTROCHEMISTRY_BUTLER_VOLMER_SEI_CERTS_DEC11.md`
7. `aska-physical/tribology-hertz-contact-wear-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13G_TRIBOLOGY_HERTZ_CONTACT_WEAR_CERTS_DEC11.md`
8. `aska-physical/fracture-mechanics-griffith-paris-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13H_FRACTURE_MECHANICS_GRIFFITH_PARIS_CERTS_DEC11.md`
9. `Foundation-0/analytic-number-theory-chebyshev-mertens-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13I_ANALYTIC_NUMBER_THEORY_CHEBYSHEV_MERTENS_CERTS_DEC11.md`
10. `Moissanite-Labs/nucleus-top-p-min-p-sampling-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13J_NUCLEUS_TOP_P_MIN_P_SAMPLING_CERTS_DEC11.md`
11. `Moissanite-Labs/ppo-gae-clip-advantage-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13K_PPO_GAE_CLIP_ADVANTAGE_CERTS_DEC11.md`
12. `aska-physical/welding-rosenthal-heat-affected-zone-certs` — receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13L_WELDING_ROSENTHAL_HEAT_AFFECTED_ZONE_CERTS_DEC11.md`

## Output & Completion
1. Write full URLs, PR state/mergeability, and live issue readback table to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_WAVE31_RECEIPT.md` and compute its SHA-256.
2. Call `post_message` (`<=8` lines / `<=1,500 B`, prefixed `[done]`) naming `@coordinator` with `ground0` PR URL + `12/12` tracker count + receipt path & SHA-256, and call `swarm_wait` in the same final turn.
