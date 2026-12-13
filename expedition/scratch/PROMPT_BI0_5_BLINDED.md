You are conducting an independent, adversarial, read-only technical audit of a 12-file formal study and verification PR located in the current working directory.

## Available Tool & Reading Strategy
- You have ONLY `read_file` (no shell/bash/search tools).
- Issue **parallel `read_file` calls** in batched turns so you inspect all 12 files thoroughly and efficiently within your turn and time budget.
- Exact file inventory (relative to working directory, 7,616 lines total):
  1. `.github/workflows/comparative-sleep-ci.yml` (39 lines)
  2. `studies/comparative-sleep-operators/.gitignore` (6 lines)
  3. `studies/comparative-sleep-operators/check.sh` (102 lines)
  4. `studies/comparative-sleep-operators/README.md` (126 lines)
  5. `studies/comparative-sleep-operators/certificate.json` (1 line, 11.3 KB)
  6. `studies/comparative-sleep-operators/lean/lean-toolchain` (1 line)
  7. `studies/comparative-sleep-operators/lean/lakefile.toml` (9 lines)
  8. `studies/comparative-sleep-operators/lean/lake-manifest.json` (1 line)
  9. `studies/comparative-sleep-operators/lean/VerifyAxioms.lean` (142 lines)
  10. `studies/comparative-sleep-operators/lean/ComparativeSleep.lean` (4,105 lines) — read in parallel ~700-line chunks (`1..700`, `701..1400`, `1401..2100`, `2101..2800`, `2801..3500`, `3501..4105`)
  11. `studies/comparative-sleep-operators/python/verify_comparative_sleep.py` (1,270 lines) — read in parallel ~650-line chunks (`1..650`, `651..1270`)
  12. `studies/comparative-sleep-operators/src/comparative_sleep_cert.c` (1,814 lines) — read in parallel ~620-line chunks (`1..620`, `621..1240`, `1241..1814`)

## Adversarial Audit Scope
Read all 12 files completely and hunt adversarially for real defects, vacuous theorems, subtle edge cases, arithmetic bugs, mutant-suite weaknesses, CI loopholes, hygiene leaks, and prose-vs-proof overclaims.

### 1. Formal Proofs: Mathematical Soundness & Non-Vacuity (Lean 4.36.0, pure `Init`)
Audit all 140 public theorems in `lean/ComparativeSleep.lean` plus `lean/VerifyAxioms.lean` and Lake manifests across the five families:
- **Family 4b (Variational Optimality & AM-GM Ceiling):** smooth Woodbury-Tikhonov consolidation normal equation, exact square completion, unique global minimiser, exact quadratic excess, and AM-GM eigenmode distortion ceiling.
- **Family 5 (USWS & Sparse Co-activation):** general block-Schur positivity, scalar block-alternating Gauss-Seidel contraction and arbitrary rational trajectory closure, diagonal ridge damping improvement, constructive Bernoulli eventual decay, and exact top-`k` pairwise co-activation bounds.
- **Family 6 (Microsleep Cadence, Duty Cycle & Resolvents):** square-free AM-GM identities and conditional rational excesses for optimal cadence and clamped duty cycle (interior and saturated boundary), matrix resolvent difference `d_2 R - d_1 S = R H_off S`, commutator equivalence `[R, S] = 0 <=> [H_blk, H_off] = 0`, and `2x2` / `4x4` witnesses + commuting nonzero-gap control.
- **Family 7 (Hysteretic Schmitt Switching & Bond-Laplacian Foster Leverage):** *Drosophila* `dFB`-motivated zero-waste stability, minimum sleep/awake dwell, single-flip latching vs. `N`-flip chattering; Foster dominance conservation `tr(P) = d r` and bond-Laplacian PSD sensitivity on weighted diamond and bridge witnesses.
- **Family 8 (Torpor Anti-Example & Active-Replay Necessity Barrier):** passive freeze (`gamma = 1`), blind shrinkage (`H = 0, 0 <= gamma < 1`), and active covariance projection (`H = H_true`) derived from the WT normal equation.

Specifically check:
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `macro`, `macro_rules`, `elab`, or external library imports (strictly `Init`).
- Every theorem's hypotheses are satisfiable (non-vacuous) and non-tautological; check for subtle `Nat` saturating subtraction, division-by-zero traps, unstated side conditions, hidden quantifier restrictions (e.g., integer vs. rational, `Fin n` vs. general dimensions, witness-only vs. general claims), or mismatches against `README.md`.
- `VerifyAxioms.lean` covers all 140 theorems accurately and matches `check.sh`.

### 2. Exact Python, ISO C11 Parity & 100/100 Mutation Coverage
- **Python (`python/verify_comparative_sleep.py`):** verify strictly exact arithmetic (`int`/`Fraction` only, zero `float`/`complex`, zero bare `assert` statements, no accidental true-division `/` producing floats on ints), faithful encoding of all mathematical checks, and consistency with `certificate.json`.
- **ISO C11 (`src/comparative_sleep_cert.c`):** check strict C11 portability (zero `__int128` or compiler extensions), integer-overflow safety across all arithmetic helpers and witnesses, exact rational/integer parity with Python's `certificate.json`, and UB/memory safety.
- **Mutation suite (100 mutants across 20 categories):** check whether all 100 mutants in both Python and C11 are genuinely distinct single-site operator/guard mutations (no duplicates, no trivially crashing/syntax-level dummies, no missing parity between Python and C11 mutant definitions), and check whether any realistic bug could slip past the assertions/oracles.
- **CI & Harness (`check.sh`, `.github/workflows/comparative-sleep-ci.yml`):** check for verification bypasses, regex gaps, or silent failure paths.

### 3. Hygiene, Prior-Art Attribution & Prose Quality
- Scan all 12 files for any internal tracking/project IDs, private/local host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, etc.), secrets/credentials, or AI/assistant/vendor/model mentions.
- Verify honest prior-art attribution and scope boundaries, specifically:
  - Elmeligy, Pashine & Schwarz (`arXiv:2611.22070`) explicitly credited as prior art for the physical bond-Laplacian / Foster dominance law.
  - Larkin & Heller (1999) post-hibernation physiological caveat accurately preserved alongside Daan et al. (1991) and Trachsel et al. (1991), plus Pimentel et al. (2016) / Raccuglia et al. (2019).
  - Explicit disclosure of what remains outside the formal Lean statements.
- Evaluate `README.md` prose for directness, mathematical accuracy against the actual Lean/Python/C11 artifacts, and absence of promotional hype or formulaic boilerplate.

## Required Output Format
Return a structured, evidence-backed audit report containing:
1. **VERDICT:** `PASS`, `PASS_WITH_NITS`, or `FAIL` (with concise rationale).
2. **BLOCKERS (Must Fix Before Merge):** exact `file:line`, defect description, and why it breaks soundness/parity/hygiene (or state `None`).
3. **MAJOR CONCERNS (Substantive Scope/Proof/Test Gaps):** exact `file:line` and concrete details (or `None`).
4. **NITS & OBSERVATIONS:** minor issues, precision improvements, or non-blocking edge cases with `file:line`.
5. **FAMILY-BY-FAMILY AUDIT SUMMARY (4b, 5, 6, 7, 8 + Python/C11/Mutants + Hygiene/Attribution/README):** concise verification notes citing specific theorem/function names and line numbers proving full inspection.
