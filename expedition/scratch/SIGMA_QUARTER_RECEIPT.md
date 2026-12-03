# Completion Receipt: `EXP-SIGMA-QUARTER-OPTIMALITY`

- **Agent:** `exp-sigma-quarter-exact`
- **Date (UTC):** `2026-12-03`
- **Study Directory:** `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/`
- **Git Plan Commit (Preregistration Lock):** `a2b225cd0272253b1ed53a0d7fc3c87b153ec5aa`
- **Git Data/Verification Commit:** `132e06753e1c4bd47b1ff1b705b9098b27c625f3`
- **Novelty Classification:** `N1` | **Oracle:** `exact` | **Verdict:** `VERIFIED` (`5/5` Kill Gates PASS)

## 1. Pure-`Init` Lean 4.36.0 Formalization Receipt
- **Toolchain:** `leanprover/lean4:v4.36.0` (`lakefile.toml` `0` packages; `lake-manifest.json` `"packages": []`)
- **Public Theorems (`Spec.lean`):** **`157/157`** (`68` core `Int`/`QRat`/`PQ` + `31` Part A + `58` Part B)
- **Live Verification:**
  - `lake build -R`: `RC=0` (`7/7` jobs, `0` errors, `0` warnings)
  - `lean -DwarningAsError=true Spec.lean`: `RC=0`
  - `lean -DwarningAsError=true VerifyAxioms.lean`: `RC=0`
  - `leanchecker --fresh VerifyAxioms`: `RC=0`
- **Axiom Census (`VerifyAxioms.lean`, `157/157`):** `7 []` + `17 [propext]` + `133 [propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.

## 2. Scientific Verdicts (Part A & Part B)
- **Part A (`Sigma^{1/4}` Minimax Law & `Sigma^{1/2}` Overshoot — `KG-A` PASS):**
  - Exact Lagrange sum-of-squares identity proves `Phi(u) >= (sum |w_i| sqrt(sigma_i))^2` universally over `PQ` with equality iff `u_i = c * sqrt(sigma_i) / |w_i|` (`D^* ∝ Sigma^{1/4} |W|^{-1/2}`).
  - Isotropic `Sigma^{1/2}` gives exact zero gain (`Phi(Sigma^{1/2}) = Phi(I)`), while `Sigma^{1/4}` achieves exact 2-scale ratio `(1+r)^2 / (2(1+r^2))` -> at `kappa=100` (`r=10`), exact ratio **`121/202`** (exact reduction **`81/202 = -40.099010%`**, explicitly rejecting `121/200` via `R5-09`), matching live `wc-opti` Round 04 `Gemma-4-31B` (`-36.2% / -35.6%`) within ~4 pp.
  - Positively correlated weights (`w_i^2` comonotone with `sigma_i`): exact Chebyshev theorem proves `Phi(Sigma^{1/2}) > Phi(I)` strictly; explicit witness `441 < 451 < 505 < 802` (`+297` overshoot gap).
  - Power family `alpha = p/q`: exact reflection symmetry `Phi(1/4 - delta) = Phi(1/4 + delta)`, strict global uniqueness at `alpha^* = 1/4`, and strict unimodality away from `1/4`.
- **Part B (Block-Commensurability & Cross-Block Scale-Cancellation — `KG-B-EXACT` & `KG-B-SIM` PASS):**
  - Exact `H_4 ⊗ Had.16.3` orthogonality (`64 I_64`), Kronecker factorization `(H_4 ⊗ I_16) B16_8 = 2 U64_8`, non-symmetry/non-involutivity of `Had.16.3` (`(Had163^2)[1,1] = 8 != 16`), `2x` tighter Walsh cross-coherence (`<= 8` on `r >= 9`, `<= 32` on `r % 16 >= 9`), all `64` single spikes (`1/8` peak/RMS, `4x` tighter `S_64` than `B_16`, `64x` vs `I_64`).
  - Universal simultaneous parametric separation on `xParam(M, b)`: `S_16(B_16) < S_16(U_64)` (`+3072 Mb + 12288 b^2`) for all `M >= 0, b > 0` AND `S_64(U_64) < S_64(B_16)` (`+768 (M-4b)(M+4b)`) for all `M > 4b > 0`.
  - Exact inter-block scale-cancellation obstruction: `PhiBlock16(sb, ub) = PhiBlock16(sb, 1)` identically (zero gain for `B_16`), whereas coupled `U_64 + Sigma^{1/4}` reduces the objective by `32/57` (`-43.86%`) on `sb = [10, 3, 2, 1]`.
  - 5-seed deterministic simulation (`[1001..1005]`, `N=2048`): `5/5` on all 4 locked regimes — `S14+Had.16.3` wins `INT4_g16` (`regime_intra_heavy`, `0.00236` vs `0.00261`) & `NVFP4_g16` (`regime_intra_subgauss`, `0.00832` vs `0.00843`); `S14+Id` wins `NVFP4_g16` (`regime_intra_heavy`, `0.00390`, reproducing Round 04 `Qwen3-14B`); `S14+U_64` wins `NVFP4_g64`/`INT4_g64` (`regime_intra_heavy`) & all 4 quantizers (`regime_inter_het`, `-46.1%` vs `B_16` `+0.9%`); strict 4-way chain `D^*+U_64 < S14+U_64 < Id < S12+U_64` on `regime_corr_overshoot` (`5/5`).

## 3. Rigor, Mutation & Audit-Check Receipts
- **R5 Negative Controls:** `18/18 PASS` (`R5-01..R5-18`, exact refusal codes).
- **Mutation Gate (`aletheia mutate verify_sigma_quarter.py`):** **`87/87` (`100.0%`) killed, `0` survived**, `null_mutant: passed`, `truncated: False`.
- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, single-thread BLAS, CPU-only `max_rss_kb <= 83,212 KB`):**
  - `verify_sigma_quarter.py` & `results.json`: `sha256: db4c3c861de35e809c5a6241bb1d3feba21a04190ebea0e7c8ae0516fead2650` (`3/3` bit-identical).
  - `test_sigma_quarter.py`: `sha256: 9191f1823ffde5e3e327172988ed217f914638460fbcf88a259ff9cbdcea91ff` (`3/3` bit-identical).
- **`aletheia audit-check`:**
  - Exact brief command (`--safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors`): **`PASS` (`0` findings, `13` files scanned, `2` Lean files `0` findings/notices)**.
  - With `--scripts verify_sigma_quarter.py test_sigma_quarter.py`: **`PASS` (`0` findings, `r4_scripts_checked=2, r4_scripts_passed=2`)**.

## 4. Artifact SHA-256 Manifest (`studies/sigma_quarter_commensurability/`)
| File | SHA-256 |
|---|---|
| `PREREGISTRATION.md` | `1a4720d19cdb4cdc1d6af86c4fa87a1380f7ad2ff08b61fb4d9b3740cebfa5d3` |
| `cartography/frontier_portals.md` | `5dac8cfef74bcdac4cdce335dd7073fba77854011f7053c1d2e5f00b3c380f3a` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `9b640b592a59882c22adc6e97475e8b4de3fe6e0ca5959c6cb8bb5ed721b4aad` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `Spec.lean` | `8e0ca717fcadc8a0a75310ff81ebb786ad038bafa4a3421007f9214c4930c66f` |
| `VerifyAxioms.lean` | `d558e03773cb64223838660d511c050bc69a4960d7534323fd603f3680ea384f` |
| `verify_sigma_quarter.py` | `6f70a71b4a4212aa41f67d5e37cf4caa78626dd55d91e5aed62b2300a220b147` |
| `test_sigma_quarter.py` | `064ce3fe229d22dec4ba5d1036eb416cc34a155e9d95561e8b4d505af87f0258` |
| `results.json` | `db4c3c861de35e809c5a6241bb1d3feba21a04190ebea0e7c8ae0516fead2650` |
| `REPORT.md` | `fefb32f030d92026dfe0ea12229b93d068649f8e1494525365e3c173e940d35c` |
| `verification/AUDIT_LOG.md` | `511982642afed846bc86514b60771168e58b8fb02f0c2a6fda0ac54c7e5c6845` |
