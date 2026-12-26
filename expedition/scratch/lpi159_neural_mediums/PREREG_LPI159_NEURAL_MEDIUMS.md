# Preregistration: LPI-159 — Exact Mathematical Structures as Neural Network Mediums (Data, Numbers, Logic)

- **ID:** `LPI-159` (`PREREG-LPI-159-V1`)
- **Timestamp (UTC):** `2026-12-19T04:13:30Z`
- **Novelty Baseline (`Law 4`):** Default `N0` until full prior-art diff (DeltaNet, MesaNet, TTT, Abacus, xVal, RNS/CRT NNs, p-adic NNs, Order/Box/Hyperbolic Entailment Cones, SATNet/DiffLog) + `3x R4` empirical verification completes.
- **Compliance (`H4`):** Strictly non-Claude execution (`codex`, `vibe`, `devin`, `qwen`, `hermes`, `opencode`, `muse`, Gemini orchestration only).
- **Grounded Upstream Theorems:** `Foundation-0/math0#191` (`UniversalCurvatureRigidity.lean`, 177 Lean thm), `Foundation-0/continuum#87` (`TapTripod.lean`, 22 Lean thm), `Foundation-0/continuum#88` (`SchurGreenMaster.lean`, 30 Lean thm), `Foundation-0/fractals#71` (`SabraPrime.lean`, 13 Lean thm).

## Preregistered Hypotheses & Falsifiable Kill Gates

### H1 — Data Medium (Grounded Schur-Green + Second-Pivot Memory)
- **Claim:** Replacing first-order dot-product averaging with Woodbury / Faddeev-LeVerrier `O(N d^2)` Gram-whitened conditioning (`Q_T(v) = v_T^T G_T^{-1} v_T`, damping `lambda > 0`) + Bessel slack `s_T = H - Q_T >= 0` + Second Pivot `C_T^perp = G_T - v_T v_T^T / H` achieves:
  1. **H1a (Redundancy Invariance):** Under OOD `16x` distractor-key duplication (trained only at `r=1`), Schur-Green OOD MSE degradation ratio (`MSE(r=16)/MSE(r=1)`) is `<= 1.25x` AND strictly beats parameter-matched Softmax Attention & Unwhitened Linear Attention by `>= 3x` across `>= 3` seeds.
  2. **H1b (Global Contradiction Detection):** On 4-tap `K_4`-style pairwise-valid yet globally inconsistent observation sets (OOD scale/dimension), Bordered-Bessel slack `s_T` achieves AUROC `>= 0.90` AND outperforms parameter-matched pairwise Attention/MLP by `>= +0.15` AUROC across `>= 3` seeds.
- **Kill Gate K1:** FALSIFIED / DEMOTE to `PARTIAL` if `MSE(r=16)/MSE(r=1) > 2.0x` or Schur-Green fails to beat Softmax/Linear on H1a, or if Bessel slack AUROC `< 0.80` or advantage `< +0.05` on H1b.

### H2 — Number Medium (Adelic Haar-Ultrametric Residue-Tower Medium)
- **Claim:** Encoding integers via prime-power CRT residue towers `(n mod p^k)` with Haar-ultrametric tree Gram weights (`HasFullNorm.inner_digitPoint_info` + Theorem C) + archimedean `log(1+|n|)` channel enables strict OOD magnitude generalization (trained ONLY on `a, b in [1, 2000]`, tested on `[10_000, 1_000_000]`, `10x-500x` unseen scale):
  1. **H2a (OOD Exact Arithmetic & Carry Depth):** Achieves `>= 90%` OOD accuracy on `v_3(a+b)` carry depth, `(a*b) mod 36`, and `gcd(a,b,30) > 1`, beating parameter-matched `EuclideanSinusoidalMLP` and `BinaryBitsMLP` by `>= +30 pp` across `>= 3` seeds.
  2. **H2b (Negative Control / Law-5 Valuation-Only Kill):** The `ValuationOnlyAblation` (`v_p(n)` depths + `log(1+|n|)` without residue classes) MUST FAIL on `v_3(a+b)` carry depth (`<= 60%` OOD accuracy, confirming our proved `1+1=2` vs `1+2=3` obstruction at `p=3`).
- **Kill Gate K2:** FALSIFIED if `AdelicHaarTower` scores `< 80%` OOD on any of the 3 tasks or fails to beat Euclidean/Binary by `>= +15 pp`; if `ValuationOnlyAblation` exceeds `75%` on `v_3(a+b)`, flag data leakage / benchmark flaw immediately (`SOP-25`).

### H3 — Logic Medium (CAT(0) Primal-Dual Strassen + Regime-III Krein Entailment)
- **Claim:** Splitting the latent bilinear form into a symmetric SPD energy + skew-symmetric Regime-III Krein directed operator + monotone Strassen primal-dual witness gap (`Delta = phi(B) - phi(A) >= 0`) achieves:
  1. **H3a (OOD Depth, Asymmetry & Cycle Contradiction):** Trained ONLY on edge distances `d <= 2`, achieves `>= 85%` OOD accuracy on deep chains `d in {3,4,5,6}`, `>= 95%` strict asymmetry rejection on reversed pairs `(Z, A)`, and `>= 85%` cycle-contradiction detection, beating parameter-matched `SymmetricEuclidean` (which must fail asymmetry near `<= 55%`) and `UnconstrainedBilinear` by `>= +10 pp` on OOD depth/contradiction across `>= 3` seeds.
  2. **H3b (Exact-Q Tripod Embedding Wall):** Exact rational (`fractions.Fraction`) verification confirms `K_{1,3}` grounded-Green `G = I_3` has exact distortion `1`, whereas squared Euclidean `C_o = 2I_3 - 11^T` has `det = -4`, min eigenvalue `-1`, and squared distortion floor `9/4`.
- **Kill Gate K3:** FALSIFIED if `KreinStrassenMedium` fails to beat `UnconstrainedBilinear` on OOD deep chains (`d >= 4`) or cycle contradiction by `>= +5 pp`, or fails strict asymmetry (`< 90%`).

### H4 — Real LLM Stage-2 Bridge (`inkling-2-mini-base` vs Post-Trained Diffs & `SiliQuant`/`SiliSense`)
- **Claim (Deferred to Stage-2 upon H1–H3 pass):** Real Transformer attention/residual representations exhibit measurable Tripod squared-distance distortion, duplicate-key Schur drift, and missing Krein skew on arithmetic/logic prompts; lightweight drop-in Schur-Green / Adelic-Residue / Krein adapters improve OOD arithmetic/logic accuracy without degrading general language modeling (`<= 0.5%` perplexity regression).
- **Kill Gate K4:** Kill Stage-2 hardware/adapter claims if tensor-core wall-clock overhead exceeds `1.5x` or OOD gain vanishes when replacing synthetic inputs with real tokenized prompts.

## Verification & Reproducibility Rules
- Exact parameter counts logged for all models; `>= 3` independent random seeds; zero test-set tuning.
- `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) on all verification scripts.
- All results (passes, ties, and kills) logged verbatim in `verification/AUDIT_LOG.md` and `cartography/PI_IDEAS_LEDGER.md`.
