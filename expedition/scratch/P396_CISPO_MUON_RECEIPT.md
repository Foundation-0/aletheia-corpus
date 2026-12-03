# Receipt: `EXP-P396-CISPO-MUON-EXACT` (`exp-p396-cispo-muon`)

- **Study Directory:** `$HOME/Projects/expedition/studies/p396_cispo_muon_exact/`
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, single-thread BLAS, `nice -n 10`, `0` local GPU calls).
- **Quarantine & Clean-Room Compliance (`Law 3` / `Law 4` / `SOP-23`):** `MiniMax-AI/MiniMax-M4` (`license: null`) strictly quarantined (`0` code/weight/PDF reuse). All facts taken strictly from `$HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md`; every Lean proof, exact-`Q` 10-step Polar-Express minimax schedule (`cushion = 0.024, safety = 1.01`), Python verifier, and `cispo_objective.py` drop-in derived 100% clean-room from first principles.

## 1. Git-DAG Preregistration Lock (`Gate 8`)
- `PLAN_COMMIT`: `98203aeb217d4dabba277d8a2832b5add69a9d96` (`PREREGISTRATION.md` committed strictly before any Lean/Python implementation or results)
- `DATA_COMMIT`: `1bae5f2893be68912872c7ae792811024253988a` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Spec.lean`, `VerifyAxioms.lean`, `cispo_objective.py`, `verify_p396.py`, `test_p396.py`, `results.json`, `REPORT.md`)
- `PREREGISTRATION.md` SHA-256: `34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1`

## 2. Live Pure-`Init` Lean 4.36.0 Certification (`KG-1`)
- Toolchain: `leanprover/lean4:v4.36.0`, `lakefile.toml` / `lake-manifest.json` `packages = []` (`0` external deps).
- `lake build`: **PASS (`7/7` jobs, `0` errors, `0` warnings)**.
- `lake env leanchecker --fresh Spec`: **`RC=0`**.
- `lake env lean VerifyAxioms.lean`: **`83/83` public theorems audited** (`14` `QRat` foundations + `14` Part A + `25` Part B + `30` Part C incl. R5 sign-flip control):
  - `4` theorems: `[]` (zero axioms)
  - `13` theorems: `[propext]`
  - `66` theorems: `[propext, Quot.sound]`
  - **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `native_decide`**.
- Build directory `.lake/` cleaned post-verification (`ELF=0`, `PYCACHE=0`, `WEIGHTS=0`).

## 3. Part A–D Quantitative Verdicts
- **Part A (`KG-2` PASS):** `28/28` exact-`Q` grid (`8` GRPO dead zones, `100%` CISPO survival, bounded envelope `(1-a)|A| <= |g_CISPO| <= (1+b)|A|`, downside risk `10` GRPO vs `12/5` CISPO at `r=5, A=-2`, `C_max = 1/2` preserves `R_lex` dominance `1/2 > 1/5`, `T=8` geometric contraction exact, `H_2` floor exact). Synthetic Lean-proof RL (`50` steps): **GRPO** collapses (`ent = 0.018029 < 0.05`, `G6` halt at step `7`, pivot acc `0.16%`, `"by"` prob `99.80%`) vs **CISPO** rescues `50/50` dead-zone steps (`ent = 1.502554`, `0` halts, pivot acc `95.14%`); **`Null-1`** shuffled CISPO `0.88%`; **`Null-2`** unsafe `C_max = 1.2` violates `R=1 > R=0` (`-1/5 < 0`).
- **Part B (`KG-3` PASS):** Universal continuum Lean proof (`pe10_universal_band_enclosure`, `49` exact homogeneous degree-5 Bernstein pieces across `10` steps): `∀ x ∈ Q ∩ [10^-5, 1], pe10(x) ∈ [9969/10000, 10018/10000]` (`|pe10(x) - 1| ≤ 31/10000`). Diagonal `64×64` `[10^-5, 1.0]` check: `FP64/FP32` `[0.999900, 0.999905]`, `BF16` `[0.992188, 1.000000]` (`max_dev = 0.007812 = 1 BF16 ULP << 0.02`; dense rotated BF16 `10^-5` mantissa-floor interaction disclosed under Law 4). Standard Muon `(3.4445, -4.7750, 2.0315)` proved to undershoot at `1` (`701/1000`), overshoot & break monotonicity at `1/2` (`76087/64000 = 1.1889 > 1.0018`), fail `5`-step at `10^-5` (`0.004849 < 6/1000`), and universally expel ALL of `[0.9969, 1.0018]` below `0.72`.
- **Part C (`KG-4` PASS):** `192 = 3 × 64` (`0` padding; `∀ k, 2^k ≠ 192`; `H_256` forces `64` dead channels = `33.3%` overhead; `H_128` leaves `64D` remainder). `M_192 = I_3 ⊗ (H_4 ⊗ Had.16.3)` certified `M_192 M_192^T = M_192^T M_192 = 64 I_192`, exact `U^T` roundtrip, exact Parseval ratio `64`, strictly non-symmetric/non-involutive (`U^T` mandatory), `2×` tighter Walsh cross-coherence (`≤ 8` on `16D`, `≤ 32` on `64D`/`192D` for Class-III modes `c % 16 ≥ 9`), and **`0.0` bit-exact BF16 orthogonality error** (`right = 0.0, left = 0.0`).
- **Part D (`KG-5`/`KG-6` PASS):** Standalone zero-mandatory-dep + PyTorch-compatible `cispo_objective.py` (`cispo_torch_loss` `all_token_grads_nonzero = True`, `grpo_dead_zone_rescued_frac = 0.75`, `R_lex` `C_max < 0.80` margin guard, `G6` telemetry) ready for `wc-spec` Round 05 adoption.

## 4. Verification Gates (`R4`, `R5`, Mutation, Static Audit)
- **R5 Negative Controls:** **`18/18` caught** (`R5_01`..`R5_18`).
- **Unit Tests (`test_p396.py`):** **`11/11` OK** under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **`3x -I -B` Parity (`verify_p396.py`):** Bit-identical canonical JSON `stdout` (`6,062 B`, `sha256: 2b97c72064cacbd7f1e4648791f6f631a690acfac645ee0bc6a0cde25fd67379`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (`r4=1/1`, `wall_s ≈ 0.94–0.98s`, `max_rss_kb ≈ 570,100`).
- **`aletheia mutate` (`verify_p396.py`):** **`22/22 = 100.0%` kill rate** (`0` survivors, `null_mutant = passed`).
- **`aletheia audit-check`:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p396_cispo_muon_exact" --scripts "$HOME/Projects/expedition/studies/p396_cispo_muon_exact/verify_p396.py" --safety-scan --include-host-hygiene --prereg-check --plan-commit 98203aeb217d4dabba277d8a2832b5add69a9d96 --data-commit 1bae5f2893be68912872c7ae792811024253988a --lean-audit --allow-project-import Spec --strict-ancestors` -> **`PASS` (`0` findings, `0` lean notices, `r4=1/1`)**.

## 5. Artifact SHA-256 Manifest
| File | SHA-256 |
|---|---|
| `PREREGISTRATION.md` | `34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `57fbcb8b2340dc63744905184217791e393d1c1dfcbc8dfa59a122b2326ff55c` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `Spec.lean` | `ea735a7509de905e2e2ff87de841fd1ca918ef4ba5eb6c7a68348103cd269e9d` |
| `VerifyAxioms.lean` | `285bc80ed25f7e43ffbe5e5a4cfafb76c5469888e40f86ffad75f06daff11f06` |
| `cispo_objective.py` | `291f6f94b9e8e02a1f31ab49d1cbb2757b387eab6576669bee6b2d5c15627269` |
| `verify_p396.py` | `5d2b2a15c5e603fed04d231cf40be4a5571354ca4c4e4b1881a45d582dac2c1a` |
| `test_p396.py` | `47f4225619fdc94f1f8eb2112896b4d5dd8eaa62b04255af940b6dea30ab1a97` |
| `results.json` | `dd3edddf033ecdbf4330d2c6d8f493f6c8699a7b6584101a31055a52cffb3499` |
| `REPORT.md` | `7341be1bcc494f8d34654caa51f7ed1c81605f306c923168e832b9b79ef048ee` |
