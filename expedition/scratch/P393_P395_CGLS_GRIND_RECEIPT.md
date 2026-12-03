# Signed Verification Receipt: `EXP-P393-P395-CGLS-GRIND-EXACT`

- **Study Directory:** `$HOME/Projects/expedition/studies/p393_p395_cgls_grind/`
- **Date (UTC):** `2026-12-03`
- **Execution Envelope:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU launches, single-thread BLAS, bounded RAM via `nice -n 10`, peak RSS `24,700 KiB`).
- **Clean-Room & License Quarantine:** 100% clean-room derivation from first principles (`0` code copied from Portal 395's `33` `license: null` or `7` `AGPL-3.0` repos; `0` Mathlib / `0` Lake packages).
- **Git Preregistration DAG (`--prereg-check` PASS):**
  - **Plan commit (`PREREGISTRATION.md` locked before code/data):** `a6210e238ccae526fec778a29200f73a58c9bd3d`
  - **Data/Implementation commit:** `7dff48697bb7987651f76ea02a3af97efd0f7b8d`
  - **Working tree status:** Clean (`0` untracked/modified files, `0` `.lake/`, `0` `__pycache__/`).

---

## 1. Headline Scientific Verdicts

### Part A — Live Lean `4.36.0` Pure-`Init` Tactic × Axiom Tomography (`30 × 4 = 120` Live Cells)
- **Main Verified Library (`Spec.lean` + `VerifyAxioms.lean`):** **`84/84` theorems PASS** (`lake build RC=0`, `lean -DwarningAsError=true Spec.lean RC=0`, `leanchecker Spec RC=0`, `leanchecker --fresh VerifyAxioms RC=0`), **`9` zero-axiom (`[]`) + `75` `[propext]`-only**, **`0` `Classical.choice`**, **`0` `Quot.sound`**, **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, **`0` `Lean.trustCompiler`**.
- **`grind` Verdict (`UNSAFE_FOR_CHOICE_FREE_PURE_INIT`):** Solves `25/30` (`83.3%`, including all `7/7` `T3` nonlinear polynomial/CGLS/rank-2 det identities; fails `4` nonlinear inequalities because `cutsat` abstracts `x^2` linearly + `Nat.div_add_mod`), and **`25/25 (100.0%)` unconditionally inject `Classical.choice`** (`[propext, Classical.choice, Quot.sound]`, via unconditional entry `Classical.byContradiction` and `Lean.Grind.CommRing.Stepwise.imp_1eq`). **Must be banned from strict `0`-`Classical.choice` `wc-spec` Round 05 teacher/RL templates.**
- **`omega` Verdict (`UNSAFE_UNLESS_AND_SPLIT`):** Solves `12/30` (`40.0%`), bifurcated **`6/12` choice-free** (`[propext, Quot.sound]`) vs **`6/12` silent `Classical.choice` leak** on *every* goal containing a conjunction `P ∧ Q` — root-caused via `pp.explicit` to `@Lean.Omega.Decidable.or_not_not_of_not_and` receiving hardcoded `Classical.propDecidable`. **Verified Zero-Cost Mitigation:** `constructor <;> omega` eliminates `Classical.choice` on **all `6/6` (`100%`)** leaking goals (`[propext, Quot.sound]`).
- **`decide` Verdict (`SAFE_ZERO_AXIOMS`):** `2/30` closed ground propositions (`2/2` literally `[]` zero axioms).
- **`constructive` Verdict (`SAFE_CHOICE_FREE_PURE_INIT`):** `30/30` (`100%`, `6` `[]` + `24` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`).

### Part B — Pure-`Init` Lean `4.36.0` & Exact-$\mathbb{Q}$ CGLS Monotonicity + Co-Timed `1.6x` Thermal Cancellation
- **Arbitrary-Dimension Exact CGLS (`Spec.lean` §3 + `verify_p393_p395.py`):** Proved exact cleared-denominator orthogonality, 1-step energy drop identity, general Cauchy-Schwarz, monotonicity, strict-decrease iff `<r, q> ≠ 0`, global quadratic-excess optimality/uniqueness over all rational steps `t = tNum / tDen`, and `k`-step induction (`Spec.cgls_kstep_monotone`). Exact `Fraction` CGLS on the $5 \times 3$ Vandermonde system converges to `||A^T r||^2 = 0/1` in `3` steps (`||r||^2`: `3482/1 -> 32/35`, `orth_dot = 0/1`, `excess = 0/1`).
- **Co-Timed Paired-Anchor & Palindromic Drift Cancellation (`Spec.lean` §5 + `1.6x` Synthetic Benchmark `s = 1/1..8/5`):**
  - Null (`1/1`): Sequential `A-then-B` yields ratio `57/73` (`err = 16/73 ≈ 21.9%`, fails `self_check`, bogus `1.28x` speedup); co-timed max error = **`0/1`**.
  - True speedup (`5/4 = 1.25x`): Sequential yields `285/292` (`err = 20/73 ≈ 27.4%`, inverts winner `< 1.0`); co-timed max error = **`0/1`**.
  - Additive linear drift (`m = 3/2`): Sequential bias = `-12/1`, `ABAB` bias = `-3/2` (`-m`), palindromic `ABBA` bias = **`0/1`**.
  - Quadratic drift (`c = 1/4`, Law-4 boundary): 4-slot `ABBA` bias = `1/2` (`+2c` per pair, proved `+4c` per block in `Spec.abba_block_quad_residual`), while 8-slot Thue-Morse `ABBABAAB` bias = **`0/1`** (`Spec.thue_morse_8_quad_exact_cancel`).
  - Lexicographic `TAU` ladder: `10/10` slow (`1/101`) strictly outranks `9/10` fast (`-5006/1001`).

---

## 2. Gate Verification Matrix

| Gate | Command / Scope | Verdict |
|---|---|---|
| **Live Lean `4.36.0` + `leanchecker`** | `lake build`, `lean -DwarningAsError=true Spec.lean`, `VerifyAxioms.lean`, `leanchecker Spec`, `leanchecker --fresh VerifyAxioms`, `30×4=120` tomography + `PassCert_*` | **PASS** (`84/84` choice-free, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`) |
| **R5 Negative Controls** | `run_r5_negative_controls` (`R5-01..R5-20`) | **PASS** (`20/20` rejected with exact semantic codes) |
| **Mutation Testing** | `python3 -B -m aletheia mutate verify_p393_p395.py --work-root ... --test-cmd "python3 -I -B test_p393_p395.py" --max-mutants 0 --workers 4` | **PASS** (`124/124 = 100.0%` killed, `0` survived, `0` truncated, `null_mutant: passed`) |
| **`3x -I` R4 + Static & Prereg Audit** | `python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p393_p395_cgls_grind" --safety-scan --include-host-hygiene --prereg-check --plan-commit a6210e238ccae526fec778a29200f73a58c9bd3d --data-commit 7dff48697bb7987651f76ea02a3af97efd0f7b8d --lean-audit --allow-project-import Spec --strict-ancestors --scripts verify_p393_p395.py` | **PASS** (`RC=0`, `files_scanned=10`, `r4=1/1`, `lean_findings=0`, `lean_notices=0`, `safety_findings=0`, `leak_count=0`, `bare_assert=0`, `crlf=0`, `pycache=0`) |

---

## 3. Artifact SHA-256 Manifest (`studies/p393_p395_cgls_grind/`)

| File | SHA-256 |
|---|---|
| `PREREGISTRATION.md` | `f5f1085db4091938085b1cb1ef64722411671b1dd68f9967cc57f62d1e87c3f1` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `cb099be1538064c736ff762eecfbbea3efb8e301e600d5bb031938b86ff7199b` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `Spec.lean` | `f5b797758d964a83d9e348816f14a76cfbb01e514415d782fe2f797afcfcfac9` |
| `VerifyAxioms.lean` | `04a20f0ff9325262642d373711300b7e2c621afd55113522199dfc2593cdbd71` |
| `verify_p393_p395.py` | `b00ba02d3c6a91e683df7191c42cd2bb9e475b5a559e3b947037558beb610230` |
| `test_p393_p395.py` | `5ee060ad1124b332745339c6eb13befcb1a8c94d34c4d557a278d12d9e0b1080` |
| `results.json` | `61f198dea68f5ee39621cad8b3fe28900f6dfe84898c166004f04c71c09753a0` |
| `REPORT.md` | `8ba6302666cd27e10bc8d2489b8934331f0aa079d99c553c65f86a979bb7a63e` |
