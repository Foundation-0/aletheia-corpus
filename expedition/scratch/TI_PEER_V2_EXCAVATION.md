# `Moissanite-Labs/transverse-interp` Peer Activity v2 Excavation (`PR #7`, `Issue #5`, `PR #6`) & Exact-Operator Convergence Maps

- **Execution Discipline:** Strictly **READ-ONLY** on GitHub (`0` edits, `0` comments, `0` pushes, `0` merges; Issue `#2` strictly untouched; `$HOME/Projects/transverse-interp` untouched); CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Baseline Anchor:** [`TI_PR6_EXCAVATION.md`](TI_PR6_EXCAVATION.md) (`2026-12-03T09:30:25Z`, `PR #6` at `ad9bf882206dde22cf8553af22e30057a9315528`).
- **Temp Clone Hygiene:** Isolated clone in `$HOME/.cache/aletheia-snaps/ti_peer_v2/` verified and deleted cleanly after verification.

---

## 1. Complete Fresh Peer Activity Inventory (`SOP-9`)

### 1.1 `Moissanite-Labs/transverse-interp` (`isPrivate=false`, `MIT`, `pushedAt: 2026-12-03T10:32:55Z`)
- **Branches (`3`):**
  1. `main` (`2f9a51f3cddbf4918257ec9f92c6beee84c6363c`) — `9/9` sealed arms (`theory-lean`, `gl-gauge-theory`, `polymer-lean`, `superposition-grokking`, `real-llm-tomography`, `platos-key-base-instruct`, `cross-family-stitching`, `whitened-platos-key`, `simplex-polymer`).
  2. `feat/whitening-hadamard-lean` (**NEW**, `ba6996ed666aeb13630c7d23f4d7014f0be92436`) — head of **PR `#7`**.
  3. `43therean-patch-1` (`ad9bf882206dde22cf8553af22e30057a9315528`) — head of **PR `#6`**.

- **Open Pull Requests (`2` open, `0` closed/merged, `0` tags):**

| PR | Title | Author(s) | Branch / Commit | Updated (UTC) | Diff / Checks | Status Since `TI_PR6_EXCAVATION` |
|---|---|---|---|---|---|---|
| **PR `#7`** | `feat(whitening-hadamard-lean): Pure-Init Lean 4.36.0 Whitening Gauge-Invariance & Block-Hadamard Contraction Bounds` | `ahrazzle` (co-authored `Qualia`) | `feat/whitening-hadamard-lean` @ `ba6996ed666aeb13630c7d23f4d7014f0be92436` | `2026-12-03T10:32:56Z` | **`17` files (`+6969 / -5`)**; **`8/8` CI checks PASS** (`CodeQL`, `py3.11/3.12/3.13`, `empirical-arms-cpu-verify`, `lean436-formal-kernel` `17m33s`) | **NEW (`Closes #3`)** |
| **PR `#6`** | `do not merge - checkpoint only` | `43therean` | `43therean-patch-1` @ `ad9bf882206dde22cf8553af22e30057a9315528` | `2026-12-03T09:30:25Z` | `+29 -0` (`il.md` only); `8/8` CI checks PASS; `0` comments/reviews | Unchanged (`0` `.lean` files committed yet) |

- **Open Issues (`5` open, `0` comments on `#2–#5`, `0` new PRs in `Moissanite-Labs` or `Foundation-0/bayt-al-hikma` since `TI_PR6_EXCAVATION.md`):**
  - **Issue `#5`** (`ahrazzle`, `2026-12-03T09:08:44Z`): *Security/Portability Audit: `O_DIRECTORY | O_NOFOLLOW` ancestor walks traverse directory symlinks on gVisor/virtualized VFS kernels* — `0` comments; timeline cross-references `#3`, `#4`, and PR `#7`.
  - **Issue `#3`** (`ahrazzle`, updated `2026-12-03T10:32:58Z`): *Pure-Init Lean 4.36.0 Formalization of Whitening Gauge-Invariance & Block-Hadamard Contraction Bounds* — `0` comments; cross-referenced by `#5` and PR `#7` (`Closes #3`).
  - **Issue `#4`** (`ahrazzle`, `2026-12-03T07:58:38Z`): *Deterministic Paper Figure & LaTeX Summary-Table Generator Across All 9 Empirical & Formal Arms* — `0` comments, `0` PRs yet; cross-referenced by `#5`.
  - **Issue `#2`** (`orda-aska`, `2026-12-02T20:21:26Z`): *Thoughts on this work* — `0` comments; strictly untouched.
  - **Issue `#1`** (`ahrazzle`, updated `2026-12-03T07:40:38Z`): *[Breakthrough & Roadmap Tracker]* — unchanged since `TI_PR6_EXCAVATION.md`.

---

## 2. Deep Technical & Lean Verification of PR `#7` (`whitening-hadamard-lean/`)

### 2.1 Diff & Package Structure (`+6969 / -5`, `17` Files)
- **Additive CI Integration (zero edits to the 9 sealed arm directories or `.github/workflows/ci.yml`):**
  - `Makefile` (`+7 / -4`): adds `verify-whitening-hadamard` to `.PHONY`, `all`, and `clean` (`whitening-hadamard-lean/lean/.lake`, `whitening-hadamard-lean/__pycache__`).
  - `tests/run_checks.py` (`+22 / -1`): extends `cmd_lean()` with `_verify_lean_package("whitening-hadamard-lean/lean", "WhiteningHadamard", 272, env)` followed by `cmd_verify_whitening_hadamard()` (running 3-mode isolated parity `--standalone --check --test`), raising CI-checked Lean declarations to **`1,178`** (`191 + 315 + 400 + 272`).
  - `tests/test_repo_hygiene.py` (`+25 / -0`): enforces `packages == []` in `whitening-hadamard-lean/lean/lake-manifest.json`, `272` `#print axioms` lines in `VerifyAxioms.lean`, and presence of `{LICENSE, README.md, verify_whitening_hadamard.py, STAGE1_VERDICT.json, STAGE1_REPORT.md}`.
- **Pure-`Init` Lean Package (`whitening-hadamard-lean/lean/`, `leanprover/lean4:v4.36.0`, `Apache-2.0`, `packages = []`):**

| Module | Public Decls | Theorems | Verified Formal Content & Exact Operators |
|---|---:|---:|---|
| `WhiteningHadamard/FieldQ.lean` | `193` | `144` | Axiomatic `OrderedCharZeroField`, choice-free `QRat := Quot QFrac.eqv` (`qField`), `finSum`, `kronDelta`, `dotProd`, `sqNorm`, `Mat`, `matMul`, `matTranspose`, `matTrace`, `frobSq`, `HasOrthonormalCols`, `IsOrthogonal`, `IsInvertiblePair` |
| `WhiteningHadamard/WhiteningGauge.lean` | `17` | `13` | `orthCols_preserves_dotProd`, `whitened_dotProd_orth_invariant`, `whitened_sqNorm_orth_invariant`, `mahalanobis_whitened_gram_equivariant` ($(X W^\top Q^\top)(Q W X^\top) = X G X^\top$), `gl_whitened_gram_equivariant` ($X'=XA, W'=A^{-1}WQ^\top$), `matTrace_orth_conj`, `frobSq_orth_biinvariant`, `whitened_bisector_margin_invariant`, `scaled_procrustes_anisotropy_lb` ($2\|sR-\mathrm{diag}(\sigma)\|_F^2 \ge (\sigma_p-\sigma_q)^2$), `anisotropic_diag14_separation_witness_q` (`9/2` vs `0` ZCA under `rot345Mat`), `pell_d8_incentre_vs_centroid_witness_q` (`3/7 > 1/9`) |
| `WhiteningHadamard/GramSchmidtQR.lean` | `32` | `22` | Constructive `dite`-indexed `gsBasis` (`0` `Classical.choice`), `gsBasis_prefix_eq`, `gsBasis_mutual_orth`, `spanProj_residual_orth`, `spanProj_pythagorean_parseval`, `gs_qr_factorization` ($V = U R$), `gs_gram_factorization` ($V^\top V = R^\top D R$), `gs_three_vec_witness_q` (norms `2`, `3/2`, `4/3`, Parseval `2/3`, `0` discrepancies) |
| `WhiteningHadamard/BlockHadamardContraction.lean` | `30` | `21` | Unnormalized `h4Unnorm`, Sylvester `h16Unnorm` ($H_4 \otimes H_4$), `blockH4` ($4k$-channel), `h4_gram` ($H_4^\top H_4 = 4 I_4$), `h16_gram` ($H_{16}^\top H_{16} = 16 I_{16}$), `dotProd_h4`/`sqNorm_h4`, `dotProd_h16`/`sqNorm_h16`, `dotProd_blockH4`/`sqNorm_blockH4`, `sqNorm_contraction_le`, `iterated_contraction_monotone`, `groupQuantSqError_monotone`, `hadamard_spike_spreading_witness_q` (energy `1 -> 1/4 -> 1/16`, quant step sq error `1/16 -> 1/64 -> 1/256` at `L=8`) |
| **Total (`WhiteningHadamard`)** | **`272`** | **`200`** | `VerifyAxioms.lean` (`272` `#print axioms` lines) |

### 2.2 Independent Local Compilation, Axiom Audit & 3-Mode Replay (Isolated Temp Clone)
All checks ran CPU-only (`CUDA_VISIBLE_DEVICES=""`) against PR `#7` (`ba6996ed`) in `$HOME/.cache/aletheia-snaps/ti_peer_v2/`:
1. **Lean `4.36.0` Kernel & `leanchecker` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):**
   - `lake build`: **PASS** (`12/12` jobs, `0` warnings).
   - `lake env leanchecker --fresh WhiteningHadamard`: **PASS** (`RC=0`).
   - `lake env lean VerifyAxioms.lean`: **PASS** (`RC=0`, `272/272` audited):
     - **`181`** zero-axiom (`[]`)
     - **`11`** `[propext]`
     - **`3`** `[Quot.sound]`
     - **`77`** `[propext, Quot.sound]`
     - **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool` / `Lean.trustCompiler`**.
2. **Repository Hygiene & 3-Mode Python Verifier (`tests/run_checks.py --verify-whitening-hadamard`):**
   - `tests/test_repo_hygiene.py`: **PASS** (`125` files, `50` JSON, `25` Lean, `12` Python, `0` failures).
   - 3-mode isolated parity (`-I -B -W error`, `-I -B`, `-I -O -B`): **PASS** (bit-identical output, `payload_sha256 = edba62127839512b36fe9c26c4849130454173f6156f3377e44caa2765c8a706`, `overall_pass = true`, `28/28` negative tamper controls, `4/4` R5 scientific controls, `474` full-env `Lean.collectAxioms` constants with `0` unaudited, `24/24` `MILESTONE_TYPE_PINS`).

### 2.3 `Law 2` Steelman & Honest Subtle Gaps Observed in PR `#7`
- **Genuine Contributions Beyond `GLGaugeTheory` (`315`) & `PolymerLean` (`400`):**
  - `GLGaugeTheory` already covered dual bilinear readout invariance and `scaled_orth_procrustes_diag_lower_bound`, and `PolymerLean` already covered normalized `h4Mat_orthogonal` / `h16Mat_orthogonal` (using `F.half`).
  - PR `#7` newly contributes: (1) full arbitrary-$k$ constructive `gsBasis` + `V = U R` + `V^T V = R^T D R` + Parseval conservation (`0` `Classical.choice`), (2) whitened-space `gl_whitened_gram_equivariant`, `mahalanobis_whitened_gram_equivariant`, `whitened_bisector_margin_invariant` (polytope/incentre bisector bridge to PR `#6`), and `pell_d8_incentre_vs_centroid_witness_q`, and (3) unnormalized (division-free) `h4Unnorm`/`h16Unnorm`, $4k$-channel `blockH4` scaling, `sqNorm_contraction_le`, `iterated_contraction_monotone`, `groupQuantSqError_monotone`, and `hadamard_spike_spreading_witness_q`.
- **Subtle Edge Cases & Remaining Formal Gaps (Law 2 / Law 5):**
  1. **Zero-hash raw string & extended char escapes in `lex_clean_lean_source` (`verify_whitening_hadamard.py:806, 828-838`):** Raw-string detection checks `if h >= 1`, missing zero-hash `r"..."` (`h == 0`), so an unescaped backslash like `r"\"` inside Lean would fall into normal string escaping; char literals check only 1-char or `\c` (not `\xHH` / `\uHHHH`). By contrast, `wc-spec`'s `anti_goodhart_gate.py:378-385, 248-267` handles `h >= 0` and `\x`/`\u` escapes cleanly.
  2. **Leaf `O_NONBLOCK` & directory `fsync` (`verify_whitening_hadamard.py:449, 527`):** `read_regular_file_bytes` omits `O_NONBLOCK` on leaf `os.open` (it checks `lstat` `S_ISREG` pre-open and `fstat` `(st_dev, st_ino)` post-open, leaving only a sub-microsecond FIFO-swap open window), and `atomic_write_lf_utf8` calls `os.fsync(tfd)` without `os.fsync(dir_fd)` after `os.replace`.
  3. **Whitened-space bisector assumption (`WhiteningGauge.lean:229-241`):** `whitened_bisector_margin_invariant` applies `Q` covariantly to hyperplane normals (`matVec F k k Q u1`, `u2`), preserving Euclidean margins because `Q^T Q = I_k`; it does not convert unnormalized ambient normals without $W^{-\top}$.
  4. **Three Exact Operators Still Missing from PR `#7`:** (a) $G$-metric Mahalanobis GS and explicit Double-GS idempotence / `H_4`/`H_16` GS fixed-point theorems (`GramSchmidtQR` is Euclidean `dotProd`), (b) $16k$-channel `blockH16` scaling (`BlockHadamardContraction` defines `blockH4` only), and (c) $\pm \mathrm{rows}(H_{16}) \leftrightarrow \mathrm{RM}(1,4)$ and `BW_16` lattice geometry.

---

## 3. Thorough Audit of Issue `#5` (`O_DIRECTORY | O_NOFOLLOW` gVisor VFS Bypass)

### 3.1 Verification Across All `9/9` Sealed Verifiers
We inspected all 9 exact file locations cited in Issue `#5`:
- `theory-lean/verify_theory.py:181-208` (`_open_parent_dirfd_nofollow`)
- `gl-gauge-theory/verify_gl_gauge.py:276-298` (`_open_parent_dirfd_nofollow`)
- `polymer-lean/verify_polymer_lean.py:528-552` (`_open_dir_chain_nofollow`)
- `superposition-grokking/verify_superposition_grokking.py:107-130` (`_open_dir_nofollow`)
- `real-llm-tomography/verify_llm_tomography.py:192-217` (`_open_dir_chain_nofollow`)
- `platos-key-base-instruct/verify_platos_key.py:243-269` (`_open_dir_chain_nofollow`)
- `cross-family-stitching/verify_cross_family.py:288-305` (`_open_dir_chain_nofollow`)
- `whitened-platos-key/verify_whitened_platos_key.py:329-346` (`_open_dir_chain_nofollow`)
- `simplex-polymer/verify_simplex_polymer.py:434-452` (`_open_dir_chain_nofollow`)

**Root Cause Confirmed `9/9`:** Every single one of the 9 sealed verifiers walks ancestor segments using `os.open(seg, O_RDONLY | O_DIRECTORY | O_NOFOLLOW, dir_fd=...)` without a preceding `os.lstat(seg, dir_fd=...)` + post-`openat` `(st_dev, st_ino)` `fstat` parity check. Additionally, `cross-family-stitching/verify_cross_family.py:290` and `whitened-platos-key/verify_whitened_platos_key.py:331` apply `os.path.normpath(os.path.abspath(...))` prior to walking, collapsing `..` lexically instead of rejecting `..` segments fail-closed.

### 3.2 Native Linux Reproduction & Resolution in PR `#7`
- Running the 3 `--test` suites flagged by Issue `#5` on native Linux (`CUDA_VISIBLE_DEVICES=""`):
  - `theory-lean/verify_theory.py --test`: **PASS** (`23` tamper controls, `6` R5 scientific controls)
  - `polymer-lean/verify_polymer_lean.py --standalone --check --test`: **PASS** (`28` tamper controls)
  - `platos-key-base-instruct/verify_platos_key.py --check --test` (`aletheia-gpu` venv): **PASS** (`25` tamper controls)
- **Diagnostic Confirmation:** Native Linux returns `ELOOP` on `openat(..., O_DIRECTORY | O_NOFOLLOW)` for directory symlinks (`ubuntu-latest` CI stays green), whereas gVisor (`runsc`) resolves directory symlinks through `O_DIRECTORY | O_NOFOLLOW`. Only 3/9 `--test` suites (`theory-lean` `T23`, `polymer-lean` `T20`, `platos-key` `R5_STG_DIR_SYMLINK_FAIL`) actively probe *ancestor-directory* symlinks (while the other 6/9 test leaf or staging-root symlinks), explaining Issue `#5`'s exact `3/9 fail / 6/9 pass` split under gVisor.
- **Verified Fix in PR `#7`:** `whitening-hadamard-lean/verify_whitening_hadamard.py:380-435` pairs `os.lstat(seg, dir_fd=fd)` (`S_ISLNK` rejection pre-open) with `os.open(..., O_DIRECTORY | O_NOFOLLOW)` and `os.fstat` `(st_dev, st_ino)` parity per segment, passing `T20_NOFOLLOW_SYMLINK_GUARDS` (`lines 2691-2711`).

---

## 4. Exact-Operator Convergence Maps (`Law 5` — Zero Forced Bridges)

### 4.1 `Foundation-0/wc-opti` (`13f79cb`)
- **Current Baseline Observed:** `lean/OptiEquiv.lean` ALREADY implements `H4_symm`, `H4_orthog`, `H16_symm`, `dot_kronRow`, `H16_orthog`, `H4_roundtrip_dyadic`, `H16_roundtrip_dyadic`, `H4_dot_scale4`, `H16_dot_scale16`, `H4_parseval_energy`, `H16_parseval_energy`, and `perturbed_H4_not_orthog` over `List Int` (`0` / `[propext]`). `Round 03` (`frozen_bank_k128.py`, `quant_row0_audit.py`) targets `K % 128 == 0` including `Inkling-2-Mini` `K = 1152 = 9 * 128 = 72 * 16`.
- **Actionable Upgrades from PR `#7` & Issue `#5`:**
  1. **`blockH16` Certificate in `lean/OptiEquiv.lean`:** PR `#7` proved $4k$-channel `blockH4` scaling (`dotProd_blockH4`, `sqNorm_blockH4`). Extend `OptiEquiv.lean` with a concrete `List Int` `blockH16` ($16k$-channel tiled Sylvester $H_{16}$) + `blockH16_roundtrip_dyadic` + `blockH16_parseval_energy` covering `BLOCK_H = 128 = 8 * 16` (`tiled_attnres.py` on `Inkling-2-Mini` `H = 2304 = 144 * 16`) and `K = 1152 = 72 * 16`.
  2. **Quantization Error Bound Alignment:** `groupQuantSqError_monotone` + `hadamard_spike_spreading_witness_q` (`1/16 -> 1/64 -> 1/256`) establish the exact `16x` step-error reduction model behind non-weight-altering diagnostic conditioning probes paired with `audit_quant_linear_row0` / `audit_nvfp4_bank_row0`.
  3. **Issue `#5` Directory Symlink Hardening (`scripts/check_submission_readiness.py:171-181`):** `os.walk(repo_root, followlinks=False)` checks `fpath.is_symlink()` on files only; add `os.path.islink` checks on `dirnames` before filtering so symlinked directories fail readiness explicitly instead of being skipped.
- **`NO_FORCED_BRIDGE` Walls:** Do NOT modify `NVFP4` (`e2m1` + `1x16 e4m3`) or `MXFP8` (`1x32 e8m0`) `FrozenExpertBank` encodings or violate `judging.py` parity (`step1_loss <= 1.0%`, `mean_loss <= 0.5%`, `signals <= 1.25%`).

### 4.2 `Foundation-0/wc-spec` (`c783929`)
- **Current Baseline Observed:** `Round 02b` (`experiments/round_02_scale_ladder/REPORT.md`) selected `google/gemma-4-31B-it` (`7/120` `p@1`, `15/120` `p@4`, `20/120` `K=2 REPL`, `T4 = 0/1/3`). `src/wc_spec/data/build_ground0_corpus.py:289` already indexes `Moissanite-Labs/transverse-interp` (`201` decls in `DAY1_CORPUS_STATS.md`), while `gauge_whitened_lora.py:114-119` and `actgra_lora.py:72-80` still run Euclidean `double_gs_qr(x_keep.T)`.
- **Actionable Upgrades from PR `#7` & Issue `#5`:**
  1. **Immediate `+272` Decl / `+200` Theorem Corpus Expansion (Post-PR `#7` Merge):** Re-running `build_ground0_corpus.py` after PR `#7` merges adds `200` Pure-`Init` theorems (`FieldQ` `144`, `WhiteningGauge` `13`, `GramSchmidtQR` `22`, `BlockHadamardContraction` `21`), heavily weighted toward `T2_algebra_qrat` and `T4_matrix_gauge_spectral` (`_classify_tier` lines `118-123`) where `gemma-4-31B-it` scored `T4 = 0/1/3`. *(Respect `ground0_rlvr_tasks.py:166` `max_prelude_chars = 2400`: `NO_FORCED_BRIDGE` against inlining `1792`-line `FieldQ.lean`; feed full-file SFT + distilled compact `T2–T4` templates.)*
  2. **`P4` Unnormalized $U D^{-1} U^\top$ & $G$-Metric GS (`gauge_whitened_lora.py`, `actgra_lora.py`):** Replace Euclidean `double_gs_qr(x_keep.T)` with PR `#7`-certified unnormalized `gs_qr_factorization` / `gs_gram_factorization` ($U D^{-1} U^\top$ in FP64, zero intermediate $\sqrt{\cdot}$) and Mahalanobis metric $\langle u, v \rangle_G = u^\top G v$ (`mahalanobis_whitened_gram_equivariant`, `gl_whitened_gram_equivariant`) + FP32 / `RoundingRemainder4Bit` master storage before BF16 forward cast.
  3. **`AntiGoodhartGate` Cross-Audit & Issue `#5` Hygiene:** Cross-port `verify_whitening_hadamard.py`'s compiled `env.header.moduleData` `Lean.collectAxioms` check + `#check @...` signature pinning (`MILESTONE_TYPE_PINS`) alongside `anti_goodhart_gate.py`'s superior `h >= 0` zero-hash `r"..."` lexer; add `dirnames` symlink rejection in `wc-spec/scripts/check_submission_readiness.py:96-105` and use Issue `#5`'s `os.lstat` + `(st_dev, st_ino)` guard for any container file-walkers.

### 4.3 `EXP-TI-SCALE-01` (`PREREG_EXP_TI_SCALE_01.json`, `14B–31B` on Modal `1x H200`)
- **`Kill Gate 1` (`W_white` at `Qwen3-14B <-> gemma-4-26B-A4B-it <-> gemma-4-31B-it`):** `WhiteningGauge.scaled_procrustes_anisotropy_lb` proves quantitatively why unwhitened scaled orthogonal Procrustes $s R$ incurs irreducible Frobenius lower bound $\frac{1}{2}(\sigma_p - \sigma_q)^2$ whenever singular spectra spread, while `gl_whitened_gram_equivariant` and `mahalanobis_whitened_gram_equivariant` guarantee exact zero-drift recovery under $W_{\mathrm{white}}$ modulo $O(k)$.
- **`W_white`-Aligned SAE & Polytope Geometry (`EXP-TI-SCALE-01` + `EXP-P387-TI-SAE-GAUGE`):** `whitened_bisector_margin_invariant` proves that whitened-space hyperplane margins and medial-axis bisector equidistance remain exact invariants under $GL(d)$ gauge transforms + $O(k)$ orthogonal rotations ($Q^\top Q = I_k$), directly motivating `W_white` ZCA/polar alignment before comparing rotated vs unrotated SAE feature survival.
- **`Kill Gate 3` (`Had.16.3` vs `Block-H4` at `14B–31B`):** `BlockHadamardContraction` (`sqNorm_blockH4`, `sqNorm_h16`, `groupQuantSqError_monotone`, `hadamard_spike_spreading_witness_q`) establishes the exact `4x` (`1/4` vs `1/16`) peak coordinate-energy spread and `1/64` vs `1/256` (`16x` vs raw) quantization step-error contraction ratio distinguishing `H_16` from `Block-H4`.

### 4.4 `EXP-P387-BW16-HAD16` (`BRIEF_p387_bw16_had16.md`)
- **Direct Formal Reuse:** `WhiteningHadamard/BlockHadamardContraction.lean` already certifies Deliverable `(a)` (`h4Sign`, `h4Unnorm`, `h16Unnorm = H_4 ⊗ H_4`, `h4_gram` = `4 I_4`, `h16_gram` = `16 I_16`, `dotProd_h16`, `sqNorm_h16`, `groupQuantSqError_monotone`, and `hadamard_spike_spreading_witness_q`) in Pure-`Init` Lean `4.36.0` (`<= [propext, Quot.sound]`).
- **Exact Remaining Deliverables NOT Yet in PR `#7`:**
  1. Explicit bit-bijection `b = (1 - h) / 2` between $\pm \mathrm{rows}(H_{16})$ and the `32` codewords of `RM(1,4)` (`1` wt-0, `30` wt-8, `1` wt-16, $d_{\min} = 8$);
  2. Exact Construction-A lattice invariants comparing `2Z^16 + RM(1,4)` vs true Barnes-Wall `BW_16` (`2Z^16 + RM(2,4)` / `vol` and `min_norm_sq`);
  3. Empirical CPU quantizer benchmark (`Had.16.3` vs `GSR-64` (`FWHT64`), `Z^16`, `NVFP4`, `E_8`, and `glc_kv_cache` vs `3bK/2bV Had.16.3`).

---

## 5. Audit & Cleanliness Receipt
- **Temp Clone Path:** `$HOME/.cache/aletheia-snaps/ti_peer_v2/` — deleted cleanly (`exists == False`).
- **GitHub Writes / Mutations:** `0` (`READ-ONLY` strictly enforced; Issue `#2` and `$HOME/Projects/transverse-interp` untouched).
- **Local GPU Launches:** `0` (`CUDA_VISIBLE_DEVICES=""`).
