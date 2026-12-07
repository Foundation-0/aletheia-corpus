# Worker Brief: `hy4-sihlq-verify` (`EXP-HY4-SIHLQ-STEALTH-BBP` — Adversarial Verification & Formalization of Tencent `hy4` Discoveries)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Work strictly inside `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/` (0 local GPU; ZERO git writes in `$HOME/Projects/wc-opti` or `$HOME/Projects/wc-spec` — READ-ONLY inspection of `$HOME/Projects/expedition/scratch/HERMES_HY4_DISCOVERY.md`, `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/`, and `$HOME/Projects/wc-opti/round_05/`!).

## Scientific Mandate (Laws 2, 3, 4, 5 — Zero Blind Trust!)
Read `$HOME/Projects/expedition/scratch/HERMES_HY4_DISCOVERY.md` carefully. A fresh external model family proposed two bold, falsifiable breakthroughs. Your job is **honest adversarial steelmanning & exact verification** (report `FALSIFIED` honestly if any claim breaks on real statistics, and tighten to the exact true operator!):

### Arm A — `SIH-LQ` (Support-Isolated Hybrid Lattice Quantizer) & Critical Kurtosis Flip $p_c = 36/37$
1. **Exact Derivation & Verification of the Spiky-Row Flip Threshold:**
   - Independently re-derive the exact rational formula for the spike-concentration / kurtosis threshold ($\kappa_c$ / $p_c$) where `Id` overtakes `U_64` on `NVFP4_g16` (checking whether `p_c = 36/37`, `kappa_c = 57.59` is exact or an approximation under a specific noise model — report exact formula & domain!).
   - Test `SIH-LQ` = isolate top-$k$ outlier channel(s) in an unrotated block `I_k` + apply orthogonal rotation `U` (`U_{64-k}` / padded `U_64` / `Had.16.3`) on bulk channels + lattice quantize (`BW_16^int` / `E_8` vs scalar `NVFP4_g16` / `INT4_g64`)!
   - **CRITICAL REALITY CHECK:** Compare `Id`, `U_64`, `D^*+Id`, `D^*+U_64`, and **`D^* + SIH-LQ`** on BOTH:
     (a) synthetic heavy-tailed spike regimes matching `hy4`'s test AND
     (b) **realistic `L2_gate_proj`-matched spike+bulk distributions** calibrated from `$HOME/Projects/wc-opti/round_05/` (READ-ONLY!) — including the EXACT overhead bits for storing the outlier index mask ($k$ indices per 64/block)!
   - Report honest **net bit-rate-adjusted SQNR & MSE** (if `+15.8..+20.7 dB` holds ONLY without counting outlier bit overhead or ONLY at extreme synthetic spikes, expose that honestly and measure the TRUE net win at matched bit-rate!).

### Arm B — Opposite-Sign BBP Stealth Attack vs `G10_BBP` (`bbp_early_stop.py`) & Certified Rank-Growth Defense
1. Read `$HOME/Projects/expedition/studies/p400_beckmann_bbp_exact/` (`bbp_early_stop.py`) READ-ONLY.
2. Construct a **real, non-tautological adversarial test (`200` trials)** of `hy4`'s **Opposite-Sign BBP Stealth** attack (where rank-2 / paired opposite-sign / orthogonal sub-threshold perturbations hide inside the Marchenko-Pastur bulk OR cancel signed trace/mean statistics!).
   - Measure the exact detection rate of vanilla `G10_BBP` (`bbp_early_stop.py`) vs our hardened **Certified Rank-Growth Detector** (combining top singular-value BBP spike + Schatten-$2$/Schatten-$4$ bulk excess + subspace-alignment / cumulative Frobenius drift + R5 controls!).
   - Report honest numbers (`0` cherry-picking — if vanilla `G10_BBP` already catches some or fails `0/200`, report the exact live measured rate!).
3. Build a clean drop-in upgrade module `src/certified_rank_growth.py` ready to drop straight into `wc-spec` Round 06 & `Proof-Carrying Loom` (`HALO`)!

### Arm C — Pure-`Init` Lean 4.36.0 Exact Formalization (`lean/Hy4SihlqBbp.lean` + `lean/VerifyAxioms.lean`)
- Zero Mathlib, zero `Classical.choice`, zero `sorry`, `leanchecker --fresh RC=0`, `#print axioms ⊆ {propext, Quot.sound}` (ZERO `grind`; use `repeat' constructor; all_goals omega` on multi-field structs!).
- Prove `>=65` Pure-`Init` theorems covering:
  1. Exact spike-vs-bulk distortion inequality & critical kurtosis crossover (`Id` vs orthogonal mixing).
  2. Exact **Support-Isolation Dominance Theorem (`SIH-LQ`)**: isolating an exact spike subspace `I_k` strictly dominates both pure `Id` and pure full-block rotation `U_n` whenever bulk has nonzero spread and spike exceeds the exact threshold!
  3. Exact **Opposite-Sign Cancellation Obstruction** (showing signed trace/linear statistics vanish on `+v ⊗ u - v ⊗ u'` while Schatten-2 / squared singular-value sum `tr(A^T A)` strictly grows!) + **Conservative Meta-Gate Monotonicity (`V_{g+1} ⊇ V_g`)** (a verifier lattice that can ONLY tighten, never weaken!).

### Arm D — Gates & Packaging
- Full test suite `tests/test_hy4_sihlq_bbp.py`: `3x -I -B` bit-identical (`0` bare `assert`s, domain-valid R5 controls), `aletheia mutate` (`100.0%` kill rate!), `audit-check <dir> --safety-scan --lean-audit --allow-project-import Hy4SihlqBbp` (`0` findings, `0` host paths, `0` secrets!).
- Write concise `STUDY_REPORT.md` + `STAGE1_VERDICT.json` with exact SHAs & honest Law-4 verdicts (`PROMOTE` / `PARTIAL` / `FALSIFIED` for each claim!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: honest verdicts on `SIH-LQ` (synthetic vs real-overhead net dB!) & `Opposite-Sign BBP Stealth` (vanilla vs Certified Rank-Growth detection rates!), Pure-`Init` Lean theorem count + `leanchecker --fresh RC=0`, `3x -I` + `mutate` kill %, `audit-check` findings, and `STUDY_REPORT.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
