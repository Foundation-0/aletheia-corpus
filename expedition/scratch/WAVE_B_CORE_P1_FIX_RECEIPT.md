# Wave B Core P1 Remediation Receipt (`siliquant` & `math0`)

- **Date (UTC):** `2026-12-04`
- **Owner:** `fix-core-p1`
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_DEC04.md`
- **Execution Mode:** CPU-Only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`), **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`remote_feat=0` across all 4 repos)**.

---

## 1. Repository & Commit Summary

| Repository (`isPrivate: false`) | Branch | Prior SHA | New Local SHA | Action | Git Tree | Remote Push |
| :--- | :--- | :---: | :---: | :--- | :---: | :---: |
| `Moissanite-Labs/siliquant` | `feat/beehive-e8-bw16-posttrain-kn` | `4236e00278cd5a496d1c00e767b2040a346b7293` | `586d988d347a10bbcc061d7ebaf2bee5f7c29192` | Remediated `P1-1` (`4/16` exact `Z1` levels + tests + docs) | Clean (`dirty=0`) | `0` (`HOLD`) |
| `Foundation-0/math0` | `feat/quasimetric-holonomy-universal-jerk` | `3b3490f984bdb8f15a39f054842ca766ea1ab7e2` | `0d35611c188b192b5ed43f14cce0a84862f99e63` | Remediated `P1-1` (`127/127` `VerifyAxioms.lean` + exact-name verifier) | Clean (`dirty=0`) | `0` (`HOLD`) |
| `Moissanite-Labs/silikernels` | `feat/detreduce-core-fix-a` | `9ce31a26ef9e23c345f77f5ec069b504962714b2` | `9ce31a26ef9e23c345f77f5ec069b504962714b2` | Left untouched at `PASS` (see Section 4) | Clean (`dirty=0`) | `0` |
| `Moissanite-Labs/silitrain` | `feat/grand-convergence-bio-jerk-s5` | `205fc1992313c1f8b84445c138bfc3b504621305` | `205fc1992313c1f8b84445c138bfc3b504621305` | Left untouched (`3/3` unanimous `PASS`) | Clean (`dirty=0`) | `0` |

---

## 2. `Moissanite-Labs/siliquant` Remediation (`586d988d347a10bbcc061d7ebaf2bee5f7c29192`)

### Changes (`3` files, `+41/-14L`)
1. `studies/beehive-e8-bw16-posttrain-kn/beehive_lattice_kn.py`:
   - Fixed `_scalar_z1_quantize_row(row, m_mod)` to use exact symmetric `M`-level quantization `((idx - (M - 1) / 2) * step)` for `idx in {0, ..., M - 1}` (true mid-riser `4` levels at `m_mod=4` and `16` levels at `m_mod=16`, replacing the prior `M - 1` `3`/`15`-level clamp).
   - Added fail-closed input checks (`type(m_mod) is int and m_mod >= 2`, non-empty `row`, finite elements, and `type(n_rows) is int and n_rows > 0`).
2. `studies/beehive-e8-bw16-posttrain-kn/test_beehive_lattice_kn.py`:
   - Added explicit unit checks verifying exact cardinality `4` (2-bit, `m_mod=4`) and `16` (4-bit, `m_mod=16`) unique quantizer levels on a 256-point dense ramp `[-1, +1]`, plus level symmetry (`< 1e-12`) and uniform step spacing (`< 1e-12`).
   - Added fail-closed controls for `_scalar_z1_quantize_row([], 4)` and `_scalar_z1_quantize_row([1.0], 1)` (`rejected_controls: 7`).
3. `studies/beehive-e8-bw16-posttrain-kn/README.md`:
   - Updated Beehive `E8 + H64` vs true equal-rate `4`/`16`-level scalar `Z1 + H64` verified gains (`-14.923%` at `2 bpw`, `-11.717%` at `4 bpw`) and clarified `bent_4` multi-outlier vs single-spike NVFP4/INT4 regimes.

### Verification Evidence (`siliquant`)
- **Verified Metrics (`seed=2026`, `n_rows=12`):**
  - `2 bpw` (`m_mod=4`, `z1_2bit_unique_levels=4`): `mse_z1_h64 = 0.225396`, `mse_beehive_e8_h64 = 0.19176`, **`e8_vs_z1_h64_reduction_pct = 14.923%`** (`-14.9%`), `max_voronoi_roundtrip_err = 0.0`.
  - `4 bpw` (`m_mod=16`, `z1_4bit_unique_levels=16`): `mse_z1_h64 = 0.01361`, `mse_beehive_e8_h64 = 0.012015`, **`e8_vs_z1_h64_reduction_pct = 11.717%`** (`-11.7%`), `max_voronoi_roundtrip_err = 0.0`.
- **`3x -I` Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** **BIT-EXACT PASS** (`sha256: 405b6f4765ec94eabcbea6af372967b92ac2f4fc10a0f551fee1bf7dc82996b3`).
- **CI Hygiene (`BEEHIVE_KN_HYGIENE_PASS=1`) & `aletheia audit-check --safety-scan --include-host-hygiene`:** **PASS** on all 5 staged files + study directory (`0` findings, `0` bare asserts, `0` host paths, `0` CRLF, `0` `__pycache__`).

---

## 3. `Foundation-0/math0` Remediation (`0d35611c188b192b5ed43f14cce0a84862f99e63`)

### Changes (`3` files, `+263/-19L`)
1. `packages/quasimetric-holonomy-universal-jerk/VerifyAxioms.lean`:
   - Added explicit `#print axioms` checks for all `76` public `ZeroAxiomInt.*` declarations (`1` inductive + `11` defs + `64` theorems) in `IntRingZeroAxiom.lean`, bringing total explicitly audited public declarations to **`127/127`** (`76` `IntRingZeroAxiom` + `36` `QuasimetricHolonomy` + `15` `UniversalJerkConservation`).
   - Corrected header/section counts (`11` defs, `18` core + `7` `listSum_*` lemmas = `25` theorems).
2. `packages/quasimetric-holonomy-universal-jerk/verify_holonomy_jerk.py`:
   - Replaced the weak `len(ax_lines) >= 45` check with a nested-comment/string-aware Lean declaration enumerator (`_discover_public_lean_declarations`) + `verify_axioms_static_coverage` + strict live regex `^'([A-Za-z0-9_.']+)' does not depend on any axioms$` asserting exact `127/127` declaration-name set equality (zero missing, zero extra, zero duplicates, zero non-empty axiom lines).
   - Clarified line 194 comment (`degree-6 test sequence u (outside ker d6)`).
3. `packages/quasimetric-holonomy-universal-jerk/README.md`:
   - Synced module counts (`76` + `36` + `15` = `127/127` public declarations) and included `IntRingZeroAxiom` in the documented `leanchecker --fresh` command list.

### Verification Evidence (`math0`)
- **`3x -I` Isolated Parity (`verify_holonomy_jerk.py` under `-I -B`, `-I -O -B`, `-I -B -W error`):** **BIT-EXACT PASS** (`sha256: 37ec7c8ee06ae6d8898fed7f08afab8d41e0b0c8b1054c9d531aed0417630ade`; `verify_axioms_static_coverage: 127/127 exact_name_parity=true`).
- **Live Lean `4.36.0` (`verify_holonomy_jerk.py --live-lean`, isolated temp copy so git tree stays `.lake`-free):** **PASS**
  - `lake_build_rc: 0`
  - `expected_public_declarations: 127`, `axiom_lines_audited: 127`, `all_public_declarations_covered: true`, `all_literal_empty_axioms: true`
  - `leanchecker_fresh_rc: 0` across all `4/4` modules (`IntRingZeroAxiom`, `QuasimetricHolonomy`, `UniversalJerkConservation`, `QuasimetricHolonomyUniversalJerk`).
- **Fail-Closed Negative Control (isolated temp copy removing `ZeroAxiomInt.z_lin_eq`):** **PASS** (`MATH0_NEG_CTRL_PASS=1`, rejected with `VerifyAxioms.lean missing public declarations: ['ZeroAxiomInt.z_lin_eq']`).
- **`aletheia audit-check --safety-scan --include-host-hygiene --lean-audit` (package dir + all touched files + CI workflow):** **PASS** (`11` package files, `5` Lean files checked, `0` findings, `0` notices, `0` bare asserts, `0` host paths, `0` `.lake`, `0` `__pycache__`).

---

## 4. `Moissanite-Labs/silikernels` Disposition (`Untouched at PASS`)

- `silikernels` (`feat/detreduce-core-fix-a @ 9ce31a26ef9e23c345f77f5ec069b504962714b2`) already achieved **`PASS`** (`P0=0, P1=0, P2=5`, 2/3 external auditors `PASS`) in `AUDIT_WAVE_B_CORE_DEC04.md`.
- The single dissenting `>2^122` floor (`max(-60, min(52, q_safe))`) only triggers beyond operational FP32 range (`N * max|x| > 2^122`), where `int64_tree_sum_checked` already detects overflow fail-closed (`overflow_detected=True`) and `Fix A`/`Fix B2` reject it.
- Per brief guidance ("ONLY patch `silikernels` if trivial & clean; otherwise leave `silikernels` untouched at `PASS`!"), `silikernels` was left untouched to preserve its verified `PASS` commit provenance (`9ce31a26ef9e23c345f77f5ec069b504962714b2`) with zero unnecessary churn.
