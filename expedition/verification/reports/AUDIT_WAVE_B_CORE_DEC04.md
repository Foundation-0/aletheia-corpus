# Blinded Multi-Architecture External Audit Report — Wave B P0 Public Core Repos (`silikernels`, `siliquant`, `math0`, `silitrain`)

- **Date (UTC):** `2026-12-04`
- **Protocol:** `SOP-11` Blinded Multi-Architecture External Audit, `H4` Zero-Claude Rule (`0` Claude models across any CLI or aggregator), `K-06` CPU-Only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`), Read-Only Target Repos (`0` edits, `0` pushes, `0` PRs).
- **Overall Wave B P0 Core Verdict:** **`CONDITIONAL_PASS`** — **`P0: 0 | P1: 2 | P2: 21`**
  - **`Moissanite-Labs/silikernels`** (`feat/detreduce-core-fix-a @ 9ce31a26ef9e23c345f77f5ec069b504962714b2`): **`PASS`** (`P0=0, P1=0, P2=5`; 2/3 external auditors `PASS`, 1 `CONDITIONAL_PASS` dissent on extreme-finite `>2^122` clamp/exception behavior)
  - **`Moissanite-Labs/siliquant`** (`feat/beehive-e8-bw16-posttrain-kn @ 4236e00278cd5a496d1c00e767b2040a346b7293`): **`CONDITIONAL_PASS`** (`P0=0, P1=1, P2=6`; host-reproduced `P1`: `_scalar_z1_quantize_row` uses `M-1` (`3`/`15`) instead of `M` (`4`/`16`) levels; **HOLD remote push until fixed**)
  - **`Foundation-0/math0`** (`feat/quasimetric-holonomy-universal-jerk @ 3b3490f984bdb8f15a39f054842ca766ea1ab7e2`): **`CONDITIONAL_PASS`** (`P0=0, P1=1, P2=5`; 2/3 external auditors `CONDITIONAL_PASS`: `VerifyAxioms.lean` omits `76` `ZeroAxiomInt.*` declarations despite unqualified `README.md:3` claim, though live Lean confirmed all `127/127` declarations literal `[]`; **HOLD remote push until fixed**)
  - **`Moissanite-Labs/silitrain`** (`feat/grand-convergence-bio-jerk-s5 @ 205fc1992313c1f8b84445c138bfc3b504621305`): **`PASS`** (`P0=0, P1=0, P2=5`; 3/3 unanimous `PASS`)

---

## 1. Audited Repository & Commit Manifest

| # | Repository (`isPrivate: false`) | Local Path | Staged Branch | Base (`origin/main`) | Staged Commit SHA | Changed Files | Remote Branches | Git Status |
| :-: | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 1 | `Moissanite-Labs/silikernels` | `$HOME/Projects/silikernels` | `feat/detreduce-core-fix-a` | `1ec2494c6adc` | `9ce31a26ef9e23c345f77f5ec069b504962714b2` | `5` (`999L`) | `0` | Clean |
| 2 | `Moissanite-Labs/siliquant` | `$HOME/Projects/siliquant` | `feat/beehive-e8-bw16-posttrain-kn` | `7868b979f4db` | `4236e00278cd5a496d1c00e767b2040a346b7293` | `5` (`1,220L`) | `0` | Clean |
| 3 | `Foundation-0/math0` | `$HOME/Projects/math0` | `feat/quasimetric-holonomy-universal-jerk` | `df559baf3167` | `3b3490f984bdb8f15a39f054842ca766ea1ab7e2` | `12` (`2,472L`) | `0` | Clean |
| 4 | `Moissanite-Labs/silitrain` | `$HOME/Projects/silitrain` | `feat/grand-convergence-bio-jerk-s5` | `732a7b6296f6` | `205fc1992313c1f8b84445c138bfc3b504621305` | `5` (`+1,143/-1L`) | `0` | Clean |

Total audited scope: `27` staged/modified files (`6,137` lines across the 27 files) staged in ONE isolated read-only snapshot tree at `$HOME/.cache/aletheia-snaps/wave_b_core_audit/r1/`.

---

## 2. External Auditor Provenance, Blinded Prompt Discipline & Snapshot Cleanup

- **Prompt Blindness Verification (`PROMPT_AUDIT.md`):**
  - Path: `$HOME/.cache/aletheia-snaps/wave_b_core_audit/PROMPT_AUDIT.md` (`92L`, `9,155 B`, `sha256: 7a327fa9075149c1345443f680e919d8281facdba3cd870ad24d60314ffaf1f2`).
  - Zero vendor, model, tier, or CLI names; zero host user paths; zero internal track/card IDs (`CLEAN_ZERO_MATCHES` via case-insensitive regex + `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` with `0` findings).
- **External CLI Invocations (3 Independent Non-Gemini, Non-Claude Architectures; `$0` Marginal Cloud Cost):**

| Auditor | CLI / Model | Flags & Isolation | Outcome & Coverage | Raw Log SHA-256 & Size | Raw Verdict (`P0 \| P1 \| P2`) |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **Auditor 1** | `vibe` / `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope systems --timeout 600` (`--enabled-tools read_file --max-turns 48`) | `rc=0`, `113.5s`, `32/32` `read_file` slices (`27/27` files read) | `e4cf40ac7bbbc881cfa1b898ea5f722c831e76c839c815e69d32f7fef98b3b3c` (`2,186L`, `363,381 B`) | **`PASS`** (`0 \| 0 \| 4`): `silikernels` PASS `(0,0,0)`, `siliquant` PASS `(0,0,1)`, `math0` PASS `(0,0,2)`, `silitrain` PASS `(0,0,1)` |
| **Auditor 2** | `qwen` / `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob`) | `rc=0`, `678.9s`, `44` `read_file` calls across `29` unique paths (`27/27` manifest files read) | `29a7ae29b7b8226add54890aab7e2c5a250e89deee0d68ea9dff28ce908a33a6` (`70L`, `313,022 B`) | **`CONDITIONAL_PASS`** (`0 \| 2 \| 21`): `silikernels` PASS `(0,0,5)`, `siliquant` CONDITIONAL_PASS `(0,1,5)`, `math0` CONDITIONAL_PASS `(0,1,5)`, `silitrain` PASS `(0,0,6)` |
| **Auditor 3** *(tiebreaker on split)* | `hermes` / `tencent/hy4` | `ext_worker_run.py --cli hermes --model tencent/hy4 --scope systems --timeout 1200` (`--oneshot -Q --max-turns 48`, RO snapshot `chmod -R a-w`) | `rc=0`, `949.4s`, `32/32` slices in 5 parallel `read_file` batches (`session_id: local-b379e6ae5cc6294ea337b8464610476f590be2b7286953ef56660d9dd5a7a794`) | `afa2ad7751fcede0a18065d9a79963395d4558a4d9d9b770bcdc038aa314e181` (`106L`, `20,204 B`) | **`CONDITIONAL_PASS`** (`0 \| 3 \| 12`): `silikernels` CONDITIONAL_PASS `(0,1,2)`, `siliquant` PASS `(0,0,4)`, `math0` CONDITIONAL_PASS `(0,2,2)`, `silitrain` PASS `(0,0,4)` |

- **Snapshot Isolation & Cleanup Receipt:**
  - `r1/` staged with exact `origin/main..HEAD` files (`27` files, `0` `__pycache__`, `0` `.lake`, `chmod -R a-w` during all 3 external runs).
  - Post-verdict cleanup completed cleanly: `chmod -R u+w "$HOME/.cache/aletheia-snaps/wave_b_core_audit/r1"` followed by deletion of `r1/`, prompts, and logs, and `rmdir "$HOME/.cache/aletheia-snaps/wave_b_core_audit"` (`SNAP_CLEAN=1` verified).
  - All 4 target repositories verified untouched post-audit (`git status --short` empty, `0` remote branches under `origin/<feat>`, `0` pushes/PRs).

---

## 3. Independent Deterministic Host Verification (`0` GPU, `WEIGHTS=0`, Read-Only)

All host verification ran offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) without modifying any target repo file (live Lean replay executed in an isolated temp copy subsequently deleted):

1. **`silikernels`:**
   - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `detreduce_core.test_detreduce_core`: **BIT-EXACT PASS** (`sha256: d1a0610575d12e80bcfb57f3ab5129c10c129ebc93d8e258954509ac9fd11233`).
   - `aletheia audit-check` (`detreduce_core/` + `.github/workflows/verify-detreduce-core.yml`, `--safety-scan --include-host-hygiene`): **`PASS`** (`5` files, `0` findings, `0` bare asserts, `0` host paths).
   - Host edge-case probes: `ceil_pow2(1e308)` and `fix_a_sequence_global_scale([1e308])` raised `OverflowError`; `round_fp32(1e39)` raised `OverflowError`; `safe_radix_shift(2.0**130, 1)` returned `-60` and `int64_tree_sum_checked([2.0**130], q_shift=-60)` returned `(0.0, 128.0, True)` (`overflow_detected=True`); `quantize_nvfp4_blocks16([1.0]*16, -1.0)` clamped negative scale to `2^-100` rather than raising.
2. **`siliquant`:**
   - `3x -I` on `studies/beehive-e8-bw16-posttrain-kn/test_beehive_lattice_kn.py`: **BIT-EXACT PASS** (`sha256: c805f335e50dc1fda3b7bf31ca7a0fd4ff532cd6c40fd6e5ad26b7d37033b346`).
   - `aletheia audit-check` (`studies/beehive-e8-bw16-posttrain-kn/` + workflow, `--safety-scan --include-host-hygiene`): **`PASS`** (`5` files, `0` findings).
   - Host `P1` reproduction (`_scalar_z1_quantize_row`): on `seed=2026`, `_scalar_z1_quantize_row(row, 4)` emits **`3` unique levels** (`{-1, 0, +1}`, not `4`) and `_scalar_z1_quantize_row(row, 16)` emits at most `15` levels (`11` realized on sample row, not `16`). Comparing against an equal-rate true `M`-level mid-riser `Z1+H64` quantizer (`{-M/2+0.5, ..., M/2-0.5}`) on `seed=2026, n_rows=12`:
     - `bpw=2`: reported `Z1+H64` MSE = `0.287301` vs true 4-level `Z1+H64` MSE = `0.225396` vs `E8+H64` MSE = `0.19176` (real gain is `-14.9%`, vs `-33.255%` reported against handicapped 3-level `Z1`).
     - `bpw=4`: reported `Z1+H64` MSE = `0.01438` vs true 16-level `Z1+H64` MSE = `0.013610` vs `E8+H64` MSE = `0.012015` (real gain is `-11.7%`, vs `-16.445%` reported).
3. **`math0`:**
   - `3x -I` on `verify_holonomy_jerk.py`: **BIT-EXACT PASS** (`sha256: 3f1a5b312772c20602d2a6fdb53e0dffd197ad75419048ab2ef15688e3e8849b`).
   - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import ...`: **`PASS`** (`11` pkg files + `1` workflow, `5` Lean files checked, `0` findings, `0` notices).
   - Isolated Lean `4.36.0` replay: `lake build` (`10` jobs, `RC=0`), `VerifyAxioms.lean` (`51/51` literal `[]`), `leanchecker --fresh` (`4/4` modules `RC=0`), `verify_holonomy_jerk.py --live-lean` (`overall_pass: true`).
   - Host `IntRingZeroAxiom.lean` check: enumerated all **`76`** public declarations in `namespace ZeroAxiomInt` (`IntRingZeroAxiom.lean`) and ran `#print axioms ZeroAxiomInt.<decl>` under Lean `4.36.0` -> **`76/76` literal `[]`** (`0` axioms anywhere across all `51 + 76 = 127` public declarations!).
4. **`silitrain`:**
   - `make test-3mode`: **BIT-EXACT PASS** (`R4_3X_ISOLATED_PARITY_PASS=1`; `tests/test_silitrain_cpu.py` `7/7` `sha256: 863a481706242fe8ce2a26cbc4817a8c26d41ba9ebe120915dd6633e3e7a0757`; `tests/test_bio_convergence.py` `7/7`; `silitrain/cli.py selftest --json`).
   - `aletheia audit-check "$HOME/Projects/silitrain" --safety-scan --include-host-hygiene`: **`PASS`** (`19` files, `12` `.py`, `0` findings).

---

## 4. Per-Repository Findings & Council Adjudication

### 4.1 `Moissanite-Labs/silikernels` — Verdict: **`PASS`** (`P0=0, P1=0, P2=5`)

**Verified Sound (`3/3` auditors + host):** Fix A 2-pass per-sequence `ceil_pow2(amax)` scale, NVFP4 E2M1 + OCP FP8 E4M3 RTN tables, balanced `O(log |G|)` `int64` tree reduction (`0`-ULP invariance across batch size, KV splits `1/2/4/8`, and 20 permutations under exact `exp2` and `+/-2` ULP deterministic `MUFU.EX2`), Fix B2 1-pass `s_glob=1.0` Split-K parity, honest CPU reference oracle wording (`README.md:3`), zero bare `assert`s, seeded RNGs, and SHA-pinned 3-mode CI workflow (`verify-detreduce-core.yml`).

**Non-Blocking Findings (`P2`, `5` total, including `hermes` dissenting `P1` adjudicated to `P2` for operational domain):**
1. **`[P2]` `detreduce_core/detreduce_core.py:211-224, 91-107` + `README.md:9` (`hermes` P1 / `qwen` P2, host-reproduced):** `safe_radix_shift` returns `max(-60, min(52, q_safe))`, so for extreme finite magnitudes `max_term_abs > 2^(122 - bits_n)` (e.g. `2^130, n=1` -> `-60` instead of `-69`), `N * max|x| * 2^Q > 2^62`, contradicting the unconditional guarantee in `README.md:9`. Mitigation: `int64_tree_sum_checked` detects overflow (`ovf=True`) rather than silently corrupting, and `Fix A`/`Fix B2` raise via `_require(not ovf)`. Also `ceil_pow2(1e308)` and `round_fp32(1e39)` raise uncaught `OverflowError` (`math.ldexp`/`struct.pack`) instead of `ValueError`, and `test_fail_closed_validation` (`test_detreduce_core.py:279`) catches only `(ValueError, TypeError)`.
2. **`[P2]` `detreduce_core/detreduce_core.py:176-177` (`qwen` P2, host-reproduced):** `quantize_nvfp4_blocks16` silently clamps `s_glob < 2^-100` (including negative `global_scale = -1.0`) to `2^-100` instead of rejecting `global_scale <= 0`.
3. **`[P2]` `detreduce_core/detreduce_core.py:488-496, 524` + `test_detreduce_core.py:254` (`qwen` P2 / `hermes` P2):** `simulate_detreduce_tsd_parity` hardcodes `"fix_a_ess_frac": 1.0` (so `_check(l2048["fix_a_ess_frac"] == 1.0)` is tautological) and samples `z_pi` directly as an idealized zero-drift estimator rather than invoking `int64_tree_sum_checked`; bias/RMSE comparisons on the stochastic model are genuine.
4. **`[P2]` `detreduce_core/detreduce_core.py:412-498` (`qwen` P2):** `g_rollouts <= 1` or `n_trials == 0` in `simulate_detreduce_tsd_parity` yields `ZeroDivisionError` rather than fail-closed `ValueError`.
5. **`[P2]` `detreduce_core/detreduce_core.py:150-151, 259, 313` + `test_detreduce_core.py:266-282` (`qwen` P2 / `hermes` P2):** `mufu_ex2_fp32` zeroes `xf < -126` (omitting subnormal exp2 tail); tests lack explicit probes for `-0.0`, subnormals, odd non-divisor splits (`n_kv % n_splits != 0` fails closed, while `README.md:10` says `"arbitrary KV splits (1, 2, 4, 8)"`), and `n_terms = 1`.

---

### 4.2 `Moissanite-Labs/siliquant` — Verdict: **`CONDITIONAL_PASS`** (`P0=0, P1=1, P2=6`)

**Verified Sound (`3/3` auditors + host):** Exact `int`/`Fraction` lattice chain (`RM(1,4)` 32 codewords, `d_min=8`, `{0:1,8:30,16:1}`; `E8` `det=1`, 240 roots, density `1/16`; `Lambda_A(RM(1,4))` `vol=2048`, `d_min^2=4`, 32 kissing, density `1/2048`; index-2 `BW16` `vol=4096`, `d_min^2=8`, `4,320` minimal vectors, density `1/16`, exact `128x` ratio), `H64` involution, `PostTrain-KN` diagonal (`<1e-13`) and `GL(k)` (`<1e-10`) product invariance & PTQ4 MSE drop, `bent_4` orthogonality (`<1e-14`) & flat `0.25` spectrum, zero bare `assert`s, SHA-pinned 3-mode CI workflow.

**Blocking Finding (`P1`):**
- **`[P1-1]` `studies/beehive-e8-bw16-posttrain-kn/beehive_lattice_kn.py:400-426` + `test_beehive_lattice_kn.py:70-73` + `README.md:12` (`qwen` P1, host-reproduced):** `_scalar_z1_quantize_row` claims `"exact M levels (log2(M) bpw)"`, but computes `half_range = 0.5 * float(m_mod - 1)` and clamps integer `q` to `[-math.floor(half_range), +math.floor(half_range)]`. For even `M`, this yields only **`M - 1` levels** (`3` levels `{-1, 0, +1}` = `1.585` bpw at `m_mod=4`; `15` levels `{-7..+7}` at `m_mod=16`), whereas `E8` Voronoi uses full `M` levels/dim (`4` / `16`). On `seed=2026`, this handicaps `Z1+H64` (`0.287301` vs `0.225396` for true 4-level mid-riser `Z1+H64` at `2 bpw`), inflating reported MSE gains from `-14.9%` to `-33.255%` (`2 bpw`) and from `-11.7%` to `-16.445%` (`4 bpw`). **Required fix:** Implement a true `M`-level scalar `Z1` baseline (e.g., mid-riser `{-M/2+0.5..M/2-0.5}` or asymmetric `{-M/2..M/2-1}`) and update reported `2 bpw` / `4 bpw` metrics.

**Non-Blocking Findings (`P2`, `6` total):**
1. **`[P2]` `studies/beehive-e8-bw16-posttrain-kn/README.md:12` + `beehive_lattice_kn.py:333-336, 351` + `test_beehive_lattice_kn.py:66` (`vibe` P2 / `hermes` P2):** Claims `"bit-exact ... 0 roundtrip error"`, while `_E8_VORONOI_SHIFT` deliberately introduces a `1.37e-6` dither perturbation and the test checks `rt < 1e-10`.
2. **`[P2]` `beehive_lattice_kn.py:150-207` (`qwen` P2 / `hermes` P2):** `verify_rm14_e8_bw16_chain` verifies `E8` `det=1` and 240 roots without explicitly checking root membership in `span_Z(e8_basis_rows)`, and checks `vol_bw16 = vol_lambda_a * Fraction(2, 1)` + constructs 480 Type-1 + 3,840 Type-2 = 4,320 `BW16` vectors without an explicit basis determinant or exhaustive shape exclusion proof (derived values are independently verified exact).
3. **`[P2]` `beehive_lattice_kn.py:539-581, 368-378` (`qwen` P2 / `hermes` P2):** `_jacobi_eigh_sym` silently returns after `max_sweeps=80` with absolute threshold `1e-15` and no residual check; Voronoi radial projection loop (`18` steps) does not fail closed if `_in_e8_voronoi_m` remains false.
4. **`[P2]` `beehive_lattice_kn.py:409-425, 448, 467-479` (`qwen` P2 / `hermes` P2):** `benchmark_beehive_e8_vs_z1` searches 11 scale points for `E8` vs 4 clip fractions for `Z1` (unequal search budget) and divides by `n_rows * 64` without guarding `n_rows > 0`.
5. **`[P2]` `README.md:16` + `beehive_lattice_kn.py:800-807` + `test_beehive_lattice_kn.py:146-155` (`hermes` P2):** `README.md:16` summarizes `bent_4` reducing NVFP4 and INT4 MSE generally without noting the single-spike NVFP4 sparsity trade-off documented at `beehive_lattice_kn.py:805-806` (and untested by `test_beehive_lattice_kn.py`).
6. **`[P2]` `studies/beehive-e8-bw16-posttrain-kn/*` (`hermes` P2):** Study files lack per-file `SPDX-License-Identifier` headers (note `0` `license:null` tokens; repo-level license resides outside staged diff).

---

### 4.3 `Foundation-0/math0` — Verdict: **`CONDITIONAL_PASS`** (`P0=0, P1=1, P2=5`)

**Verified Sound (`3/3` auditors + host):** Constructive pure-`Init` Lean `4.36.0` proofs (`0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`), certified `z_lin_eq` normalizer + `Nat` induction, `lake build` RC=0, `leanchecker --fresh` RC=0 on all 4 modules, exact `Fraction` companion verifier (`3x -I` bit-exact), MIT `LICENSE` + SPDX headers, and `aletheia audit-check --lean-audit PASS`.

**Blocking Finding (`P1`):**
- **`[P1-1]` `packages/quasimetric-holonomy-universal-jerk/VerifyAxioms.lean:1-69` + `IntRingZeroAxiom.lean:8-9` + `README.md:3` + `verify_holonomy_jerk.py:263-266` (`qwen` P1 / `hermes` P1x2, host-verified):** `VerifyAxioms.lean` omits the entire `IntRingZeroAxiom` module (`76` public `ZeroAxiomInt.*` declarations: `0` `#print axioms` checks), contradicting the unqualified claim in `README.md:3` (`"literal [] axioms across every theorem and definition"`) and `IntRingZeroAxiom.lean:8-9`. Furthermore, `verify_live_lean_package` (`verify_holonomy_jerk.py:263-266`) checks only `len(ax_lines) >= 45` instead of matching every expected public declaration by name against `VerifyAxioms.lean` output. *(Note: Host live Lean verification across all `76` `ZeroAxiomInt.*` declarations confirmed `76/76` — and `127/127` package-wide — report literal `[]` axioms, so proof soundness is intact.)* **Required fix:** Add `#print axioms ZeroAxiomInt.*` for all `76` public declarations to `VerifyAxioms.lean` (or explicitly scope `README.md` + `VerifyAxioms.lean` header) and enforce exact declaration-name parity in `verify_holonomy_jerk.py`.

**Non-Blocking Findings (`P2`, `5` total):**
1. **`[P2]` `VerifyAxioms.lean:5-6, 12, 25` + `README.md:7` (`vibe` P2 / `qwen` P2 / `hermes` P2):** Comments say `"9 defs"` (actually `11` listed) and `"19 core + 6 finite-sum lemmas"` (actually `18` core + `7` `listSum_*` lemmas; total `25` theorems is accurate).
2. **`[P2]` `QuasimetricHolonomy.lean:128-131` (`qwen` P2):** `sympForm_holonomy_eq_twice_area` equals `2 * ((v.1 - u.1)*(w.2 - u.2) - (v.2 - u.2)*(w.1 - u.1))`, which is twice the signed **parallelogram** area (`4x` signed triangle area); docstring wording `"twice the signed triangle area"` is imprecise by a factor of `2`.
3. **`[P2]` `QuasimetricHolonomy.lean:435-445` + `UniversalJerkConservation.lean:104, 536, 601` (`qwen` P2 / `hermes` P2):** Abstract integer theorems are genuine and non-vacuous, while analytic/continuous physics semantics (`t^0.55` snowflake in `strict_subadditive_obstructs_riemannian_1d`, `2*u(n)` on `Nat` in `d3_zero_implies_quad`, single-impulse Euler-Lagrange vs general test function `v`, unused `_hpq : p < q` in `parseval_whitenoise_obstruction`) rely on prose/Python companion rather than real-valued Lean formalization.
4. **`[P2]` `verify_holonomy_jerk.py:194` (`qwen` P2):** Comment states `"arbitrary non-polynomial test sequence u"`, whereas `u_vals` is a degree-6 polynomial (validly outside the quintic kernel `d6`, wording only).
5. **`[P2]` `.github/workflows/quasimetric-holonomy-universal-jerk-ci.yml:35` (`qwen` P2 / `hermes` P2):** Bootstraps `elan-init.sh` from `master` via `curl | sh` without checksum pinning, and omits an explicit CI bare-assert/host-path/clean-tree step (though host `aletheia audit-check --lean-audit` passes `0` findings).

**`math0` Statement-Fidelity Matrix (`33/33` Public Theorems — `0` Vacuous Hypotheses, `0` Tautologies, `127/127` Literal `[]`):**
- **`QuasimetricHolonomy.lean` (`25` theorems):** `QH-01` `skewPart_antisym` (antisymmetry), `QH-02` `skewPart_diag` (zero diagonal), `QH-03` `symPart_comm` (symmetry), `QH-04` `decompose_twice` (`sym+skew = 2D`), `QH-05` `holonomy3_eq_delta1_skew` (3-cycle = `delta1(skew)`), `QH-06` `delta1_delta0_eq_zero` (`delta1 o delta0 = 0`), `QH-07` `tversky_holonomy_zero` (symmetric+grad => 0 holonomy), `QH-08` `nonzero_holonomy_obstructs_tversky` (contrapositive), `QH-09` `sympForm_holonomy_eq_twice_area` (`2x` cross product; docstring naming P2), `QH-10` `sympForm_not_tversky` (concrete non-vacuity witness `holonomy=2`), `QH-11..17` `listSum_{add,sub,const,mul_left,zero,swap,neg}` (7 finite-sum linearity/Fubini lemmas by induction), `QH-18` `skew_double_sum_zero` (antisymmetric double sum = 0), `QH-19` `scaledCurl_div_free` (curl row-sums = 0), `QH-20` `scaledCurl_antisym` (curl antisymmetry), `QH-21` `scaledCurl_delta1` (scaled holonomy preservation), `QH-22` `hodge_grad_curl_orthogonal` (`<scaledGrad, scaledCurl>_F = 0`), `QH-23` `coopBilinear_mixed_diff` (mixed diff = `gamma`), `QH-24` `coopBilinear_obstructs_additive` (`gamma != 0` obstructs `f(u)+g(v)`), `QH-25` `strict_subadditive_obstructs_riemannian_1d` (generic abstract `hSub` => strict sub-additivity obstruction; concrete `t^0.55` checked in `Fraction` companion).
- **`UniversalJerkConservation.lean` (`8` theorems):** `UJ-01` `quad_d2_eq_two_a` (`d2(quad) = 2a`), `UJ-02` `quad_d3_zero` (`d3(quad) = 0`), `UJ-03` `d3_zero_implies_quad` (`Nat` converse via 3-step induction for `2*u(n)`), `UJ-04` `c1Kink_jerk_pos` (constructive `C^1` kink witness `E3=2`), `UJ-05` `sawtooth_amplification` (`4/16/64` exact stride-2 amplification), `UJ-06` `quintic_euler_lagrange_zero` (`d6` annihilates deg `<= 5`), `UJ-07` `discrete_euler_lagrange_impulse` (4-term summation-by-parts identity on `deltaBasis k`; general `v` in Python companion), `UJ-08` `parseval_whitenoise_obstruction` (`(q+p)^2 > (q-p)(q+3p)` with gap `4p^2 > 0`; unused `_hpq` minor).

---

### 4.4 `Moissanite-Labs/silitrain` — Verdict: **`PASS`** (`P0=0, P1=0, P2=5`)

**Verified Sound (`3/3` unanimous `PASS` + host):** Pure Python stdlib (`dependencies = []`), `O(d)` equivariance under `bent_4` (`<1e-12` for `JSAFOpt`/`CoupledBioEnsemble` vs `>1e-2` AdamW control), paired per-seed initialization/target/spike/logit/lesion comparability (`0` data leakage), `C(6,3)=20` `depth_jerk_energy`, `PlantTwoCountCa2Guard` 100% spike rejection, `CataglyphisTorusRing` `<1e-14` unit-norm preservation, safe `Makefile clean` excluding `.git`, `make test-3mode PASS`, `aletheia audit-check PASS` (`19` files, `0` bare asserts, `0` host paths, `0` internal IDs).

**Non-Blocking Findings (`P2`, `5` total):**
1. **`[P2]` `silitrain/bio_convergence.py:367-368` (`qwen` P2 / `hermes` P2, confirmed):** `WeaverBraidedSkip.__init__` evaluates `dim % n_fibers == 0` before checking `n_fibers >= 2`, so `n_fibers=0` raises `ZeroDivisionError` instead of `SiliTrainError`.
2. **`[P2]` `silitrain/bio_convergence.py:123-124, 139-148, 214, 552-553` (`qwen` P2 / `hermes` P2, confirmed):** `AdamWJerkBrake` (`beta1`/`beta2`), `JSAFOpt` (`gamma_s`), and `PlantTwoCountCa2Guard` (`cooldown_steps`/`warmup_steps`) validate finiteness but not `(0, 1)` / `>= 0` ranges (`beta1=1.0` -> `ZeroDivisionError`).
3. **`[P2]` `silitrain/bio_convergence.py:689-691, 829-831, 858-884` + `tests/test_bio_convergence.py:93-123` (`vibe` P2 / `qwen` P2 / `hermes` P2, confirmed):** `S5` system benchmark compares bundled `CoupledBioEnsemble(lr=0.075) + PlantTwoCountCa2Guard` against `AdamWJerkBrake(lr=0.05, jerk_gamma=0.0)` without per-mechanism ablation; `"blind"` seeds (`10..14`) draw from the identical synthetic generator as `primary` (`0..4`); `test_03` checks `O(d)` equivariance on one fixed `bent_4` matrix (source inspection confirms pure Euclidean ops); comment at `:829` mentions `"fibers 1..3"` while `les_err` norms all `16` coords.
4. **`[P2]` `.github/workflows/ci.yml:20-24, 89-112` (`qwen` P2 / `hermes` P2, confirmed):** Uses mutable `@v4`/`@v5` action tags without SHA pinning or `persist-credentials: false`, lacks `timeout-minutes` and `git status` clean-tree check, and writes fixed `/tmp/st_*.json` paths instead of `mktemp`. (`R4_3X_ISOLATED_PARITY_PASS` in `Makefile:40`/`ci.yml:113` is a standard CI gate marker, not a track/card ID.)
5. **`[P2]` Snapshot Diff Scope (`qwen` P2 / `hermes` P2):** `silitrain/_validation.py`, `tests/test_silitrain_cpu.py`, and `silitrain/cli.py` were outside the `origin/main..HEAD` snapshot diff (independently verified on host via `make test-3mode` and full-repo `aletheia audit-check PASS`).
