# Blinded Multi-Architecture Round-2 External Verification Report — Wave B Core (`siliquant@586d988d` & `math0@0d35611c`)

- **Date (UTC):** `2026-12-04`
- **Protocol:** `SOP-11` Targeted Blinded Round-2 External Verification (`2` non-Gemini, non-Claude external architectures), `H4` Zero-Claude Rule (`0` Claude models across any CLI or aggregator), `K-06` CPU-Only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`), Read-Only Target Repos (`0` edits, `0` pushes, `0` PRs).
- **Prior Audit & Fix Receipt:** `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_DEC04.md` -> `$HOME/Projects/expedition/scratch/WAVE_B_CORE_P1_FIX_RECEIPT.md` (`sha256: e2680f62c893a2c27f4a4a0bc358099ed66fd6dbeebb917a83e0a586caf1ce58`)
- **Overall Wave B Core R2 Verdict:** **`PASS`** — **`P0: 0 | P1: 0 | P2: 4`** *(both prior `P1` blocking findings closed cleanly; zero `P0`/`P1` regressions; safe to unhold/proceed per coordinator policy)*
  - **`Moissanite-Labs/siliquant`** (`feat/beehive-e8-bw16-posttrain-kn @ 586d988d347a10bbcc061d7ebaf2bee5f7c29192`): **`PASS`** (`P0=0, P1=0, P2=2`; 2/2 external auditors `PASS` + host-verified `4`/`16` symmetric `Z1` levels, `-14.923%`/`-11.717%` live metrics, non-vacuous cardinality control, `3x -I` bit-exact `405b6f47...`, `audit-check PASS`)
  - **`Foundation-0/math0`** (`feat/quasimetric-holonomy-universal-jerk @ 0d35611c188b192b5ed43f14cce0a84862f99e63`): **`PASS`** (`P0=0, P1=0, P2=2`; 2/2 external auditors `PASS` + host-verified `127/127` exact declaration parity, 3/3 negative controls rejected, `3x -I` bit-exact `37ec7c8e...`, live Lean `4.36.0` `lake build` + `VerifyAxioms.lean` `127/127` literal `[]` + `leanchecker --fresh` `RC=0` across `4/4` modules, `audit-check --lean-audit PASS`)
  - *(Note: `Moissanite-Labs/silikernels @ 9ce31a26` and `Moissanite-Labs/silitrain @ 205fc199` already passed in R1 and were untouched.)*

---

## 1. Audited Target Commits & R2 Remediation Diff Manifest

| Repository (`isPrivate: false`) | Branch | Base (`origin/main`) | R1 Commit -> R2 Commit (`HEAD`) | R2 Diff | Total Files in Scope | Remote Push / Dirty |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `Moissanite-Labs/siliquant` | `feat/beehive-e8-bw16-posttrain-kn` | `7868b979f4db` | `4236e002` -> `586d988d347a10bbcc061d7ebaf2bee5f7c29192` | `3` files (`+41/-14L`) | `5` (`1,247L`) | `0` remote feat / Clean (`dirty=0`, `pycache=0`) |
| `Foundation-0/math0` | `feat/quasimetric-holonomy-universal-jerk` | `df559baf3167` | `3b3490f9` -> `0d35611c188b192b5ed43f14cce0a84862f99e63` | `3` files (`+263/-19L`) | `12` (`2,716L`) | `0` remote feat / Clean (`dirty=0`, `.lake=0`, `pycache=0`) |

Total audited snapshot scope (`origin/main..HEAD` across `siliquant` + `math0`): `17` files (`3,963` lines) staged strictly read-only (`chmod -R a-w`) under `$HOME/.cache/aletheia-snaps/wave_b_core_r2/snap/`.

---

## 2. External Auditor Provenance, Clean-Prompt Verification & Snapshot Cleanup

- **Prompt Blindness Verification (`PROMPT_R2.md`):**
  - Staged at `$HOME/.cache/aletheia-snaps/wave_b_core_r2/PROMPT_R2.md` (`48L`, `5,150 B`, `sha256: 9936abb309a64261b4af5d03e2b9dfa4e7c532d1182c2e5b39a267139e391954`).
  - Zero vendor, model, tier, or CLI names; zero host user paths; zero internal track/card IDs (`BANNED_HITS: []` + `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`, `0` findings).
- **External CLI Invocations (`2` Independent Non-Gemini, Non-Claude Architectures; `$0` Marginal Cloud Cost; fail-closed `ext_worker_run.py` `route=PASS`, `h4=PASS`):**

| Auditor | CLI / Model | Flags & Isolation | Outcome & Coverage | Raw Log SHA-256 & Size | Verdict (`P0 \| P1 \| P2`) |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **Auditor 1** | `vibe` / `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope systems --timeout 360` (`--enabled-tools read_file --max-turns 48 --time-limit 360`) | `rc=0`, `48.7s`, `21` `read_file` effects (`17/17` unique manifest files read; `0` shell/write) | `92844542ed79e0bc65716e7fed11a3174da0f1b17720467b458f002ff0e21ca9` (`1,410L`, `234,629 B`) | **`PASS`** (`0 \| 0 \| 0`): `siliquant` PASS `(0,0,0)`, `math0` PASS `(0,0,0)` |
| **Auditor 2** | `qwen` / `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 600` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600s`, `<=500L` slices) | `rc=0`, `591.4s`, `26` `read_file` calls across `17/17` unique manifest files (`0` shell/write) | `a19139c2221b5262f0e9d9e0798f4a006a875ecdac5d7f0131b14fb77a36689c` (`43L`, `288,550 B`) | **`PASS`** (`0 \| 0 \| 4`): `siliquant` PASS `(0,0,2)`, `math0` PASS `(0,0,2)` |

*(Unanimous `2/2` `PASS` across both non-Gemini external architectures; no tie-breaker required.)*

- **Snapshot Isolation & Cleanup Receipt:**
  - `wave_b_core_r2/snap/` held ONLY the `17` `origin/main..HEAD` files under `chmod -R a-w` during all external runs.
  - Post-verdict cleanup completed cleanly: restored user write permissions (`chmod -R u+w`), deleted `wave_b_core_r2/` snapshot tree, prompt, and logs (`SNAP_CLEAN=1`, verified `$HOME/.cache/aletheia-snaps/` empty).

---

## 3. Independent Deterministic Host Verification (`0` GPU, `WEIGHTS=0`, Read-Only)

All host checks ran offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) without modifying either repository:

1. **`siliquant` (`586d988d347a10bbcc061d7ebaf2bee5f7c29192`):**
   - **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_beehive_lattice_kn.py`:** **BIT-EXACT PASS** (`sha256: 405b6f4765ec94eabcbea6af372967b92ac2f4fc10a0f551fee1bf7dc82996b3`).
   - **Live Metrics & Cardinality (`seed=2026`, `n_rows=12`):**
     - `z1_2bit_unique_levels: 4`, `z1_4bit_unique_levels: 16`, `rejected_controls: 7`, `overall_pass: true`.
     - `2 bpw`: `mse_z1_h64 = 0.225396`, `mse_beehive_e8_h64 = 0.19176`, `e8_vs_z1_h64_reduction_pct = 14.923` (`-14.923%`).
     - `4 bpw`: `mse_z1_h64 = 0.01361`, `mse_beehive_e8_h64 = 0.012015`, `e8_vs_z1_h64_reduction_pct = 11.717` (`-11.717%`).
     - `bent_4`: multi-outlier `nvfp4_reduction_pct = 64.065`, `int4_reduction_pct = 3.229`; single-spike `int4_reduction_pct = 84.723`, `nvfp4_reduction_pct = -27.392`.
   - **Host Edge-Case & Non-Vacuity Probes:**
     - `_scalar_z1_quantize_row` verified exact `M`-level symmetric uniform spacing across `m_mod in {2, 3, 4, 16}` (mid-riser without `0` for even `M`, mid-tread with `0` for odd `M`), `[0.0, -0.0, 0.0] -> [0.0, 0.0, 0.0]`, and `ValueError` rejection on `[]`, `m_mod=1`, `m_mod=True`, `nan`, `inf`, `n_rows=0`, `n_rows=True`.
     - **Non-Vacuity Negative Control (isolated temp copy reverting to R1 `M-1` clamp):** **PASS** — `test_beehive_lattice_kn.py` failed closed (`rc=1`: `RuntimeError: BEEHIVE_KN_CHECK_FAILED: expected exact 4 unique Z1 2-bit levels, got 3`).
   - **`aletheia audit-check --safety-scan --include-host-hygiene`:** **PASS** on `studies/beehive-e8-bw16-posttrain-kn` (`4` files, `3` `.py`, `0` findings) and `.github/workflows/verify-beehive-e8-bw16-posttrain-kn.yml` (`1` file, `0` findings).

2. **`math0` (`0d35611c188b192b5ed43f14cce0a84862f99e63`):**
   - **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_holonomy_jerk.py`:** **BIT-EXACT PASS** (`sha256: 37ec7c8ee06ae6d8898fed7f08afab8d41e0b0c8b1054c9d531aed0417630ade`).
   - **Live Lean `4.36.0` Verification (`verify_holonomy_jerk.py --live-lean`, isolated temp copy):** **PASS**
     - `lake_build_rc: 0`, `expected_public_declarations: 127`, `axiom_lines_audited: 127` (`ZeroAxiomInt.*: 76`, `InversePsychophysics.*: 36`, `UniversalJerk.*: 15`), `all_public_declarations_covered: true`, `all_literal_empty_axioms: true`, `leanchecker_fresh_rc: 0` across all `4/4` modules (`IntRingZeroAxiom`, `QuasimetricHolonomy`, `UniversalJerkConservation`, `QuasimetricHolonomyUniversalJerk`), `verify_axioms_static_coverage`: `127/127`, `exact_name_parity: true`, `overall_pass: true`.
   - **Host Negative Controls (isolated temp copies):** **3/3 PASS (rejected fail-closed)**
     1. Removed `#print axioms ZeroAxiomInt.z_lin_eq` from `VerifyAxioms.lean` -> rejected (`missing public declarations: ['ZeroAxiomInt.z_lin_eq']`).
     2. Appended `#print axioms Fake.Bogus` to `VerifyAxioms.lean` -> rejected (`unexpected declarations: ['Fake.Bogus']`).
     3. Added unlisted `theorem InversePsychophysics.extra_unlisted` to `QuasimetricHolonomy.lean` -> rejected (`expected 127 public Lean declarations, discovered 128`).
   - **`aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import ...`:** **PASS** on `packages/quasimetric-holonomy-universal-jerk` (`11` files, `1` `.py`, `1` `.json`, `5` Lean files checked, `0` findings, `0` notices) and `.github/workflows/quasimetric-holonomy-universal-jerk-ci.yml` (`1` file, `0` findings).

---

## 4. Per-Target R2 Closure Verification & Adjudicated Findings

### 4.1 `Moissanite-Labs/siliquant` (`586d988d347a10bbcc061d7ebaf2bee5f7c29192`) — **`PASS`** (`P0=0, P1=0, P2=2`)

- **R1 `P1-1` Closure Confirmed (`2/2` auditors + host):**
  - `studies/beehive-e8-bw16-posttrain-kn/beehive_lattice_kn.py:400-440` implements exact symmetric `M`-level quantization `((float(idx) - half_range) * step)` for `idx in 0..M-1` (`half_range = 0.5 * (M - 1)`), yielding mid-riser `4` (`m_mod=4`) and `16` (`m_mod=16`) levels with fail-closed guards (`type(m_mod) is int and m_mod >= 2`, `len(row) > 0`, `_require_finite`, `type(n_rows) is int and n_rows > 0`).
  - `studies/beehive-e8-bw16-posttrain-kn/test_beehive_lattice_kn.py:71-87, 182-183` non-vacuously tests exact `4`/`16` cardinality on a `256`-point ramp, symmetry `< 1e-12`, uniform spacing `< 1e-12`, and fail-closed controls `([], 4)` and `([1.0], 1)`.
  - `studies/beehive-e8-bw16-posttrain-kn/README.md:12, 16` accurately reports `-14.923%` (`0.225396 -> 0.191760`) at `2 bpw`, `-11.717%` (`0.013610 -> 0.012015`) at `4 bpw`, and `bent_4` multi-outlier vs single-spike NVFP4/INT4 regimes.
- **Minor Non-Blocking Findings (`P2`, `2` total):**
  1. **`[P2]` `test_beehive_lattice_kn.py:9` (`qwen` P2, host-confirmed):** Unused `import math` (trivial lint hygiene; zero functional or CI impact).
  2. **`[P2]` `beehive_lattice_kn.py:367-378` (`qwen` P2, host-confirmed; logged in R1):** Voronoi radial projection uses fixed `18`-iteration bisection; only affects extreme normalized inputs (`|y| >> M * 2^18`), and any residual mismatch is surfaced in `max_rt_err` rather than masked.

### 4.2 `Foundation-0/math0` (`0d35611c188b192b5ed43f14cce0a84862f99e63`) — **`PASS`** (`P0=0, P1=0, P2=2`)

- **R1 `P1-1` Closure Confirmed (`2/2` auditors + host):**
  - `packages/quasimetric-holonomy-universal-jerk/VerifyAxioms.lean:1-150` explicitly audits all `127/127` public declarations (`76` `ZeroAxiomInt.*` + `36` `InversePsychophysics.*` + `15` `UniversalJerk.*`), with accurate header counts (`11` defs, `18` core + `7` `listSum_*` = `25` theorems).
  - `packages/quasimetric-holonomy-universal-jerk/verify_holonomy_jerk.py:231-450` implements a character-by-character nested-comment/string stripper (`_strip_lean_comments_and_strings`), enumerates all `127` public declarations (`_discover_public_lean_declarations`), enforces bidirectional exact-name set parity (`verify_axioms_static_coverage`), and in `--live-lean` (`verify_live_lean_package`) matches every stdout line against `^'([A-Za-z0-9_.']+)' does not depend on any axioms$` (`0` malformed/duplicate/missing/extra lines) plus `leanchecker --fresh` `RC=0` across all `4` modules.
  - `packages/quasimetric-holonomy-universal-jerk/README.md:3, 7-20, 28-31` accurately reports `127/127` counts and includes `IntRingZeroAxiom` in `leanchecker --fresh`.
- **Minor Non-Blocking Findings (`P2`, `2` total):**
  1. **`[P2]` `verify_holonomy_jerk.py:252-304` (`qwen` P2, host-confirmed):** `_strip_lean_comments_and_strings` lacks Lean char-literal (`'"'`) and raw/interpolated string (`r#"..."#`, `s!"{...}"`) awareness (latent generality gap; zero char or raw/interpolated string literals exist in the `3` Lean source files, and any drift fails closed via exact `127`-count and set parity).
  2. **`[P2]` `verify_holonomy_jerk.py:239-244` (`qwen` P2, host-confirmed):** `_DECL_RE` modifier alternation covers `private|protected|noncomputable|partial` without `unsafe|meta|scoped|nonrec|local` (latent generality gap; none used in package, and any unlisted/mismatched declaration fails closed via `127`-count and live name parity).
