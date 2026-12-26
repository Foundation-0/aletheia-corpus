# Lean 4 + Mathlib Formalization for Erdos Problems #539 and #425

This repository contains the Lean 4 + Mathlib (`v4.36.0`) formalization, manuscript, and standalone exact rational verifier accompanying:

> **A Fifty-Three-Year Record on Erdos Problem #539 (`h(n) >= ceil(2 sqrt n) - 1`) and Eliminating the Mertens Euler Product in Erdos Problem #425 (`C < 9.48`)**
> Nakul Tiruviluamala

## Main Formalized Theorems (`Erdos539And425.lean`)

### Part I: Erdos Problem #539 (Cofactor Sets)

For a finite set `A` of positive integers, let `Q(A) = {a / gcd(a, b) : a, b in A}` and `h(n) = min_{|A|=n} |Q(A)|`.
Previous lower bounds (Erdos-Szemeredi 1973; Granville-Roesler 1999; ProofCouncil 2026) gave `h(n) >= (1 + sqrt(8n - 7)) / 2 ~ sqrt(2n)`.

In `Erdos539And425.lean`, we prove **end-to-end from the exact `Finset Nat` definition** (`0 sorry`, `0 admit`, `0 custom axioms`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

```lean
def cofactorSet (A : Finset Nat) : Finset Nat :=
  (A.product A).image (fun p => p.1 / Nat.gcd p.1 p.2)

theorem erdos539_full_book_theorem (A : Finset Nat) (hpos : ∀ a ∈ A, 0 < a) :
    4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2

theorem erdos539_ceil_two_sqrt (A : Finset Nat) (hpos : ∀ a ∈ A, 0 < a) (hne : 1 ≤ A.card) :
    Nat.ceil (2 * Real.sqrt A.card) - 1 ≤ (cofactorSet A).card
```

This improves the asymptotic lower bound by a factor of `sqrt(2)` (`+41.42%`) and strictly beats the prior bound at `n = 7, 10, 11` and for all `n >= 13` (`erdos539_strictly_beats_53yr_sota`).

We also formalize:
- `erdos539_thm2B_antidiag_suspension` and `erdos539_thm2B_dim_reduction`: direct `2d`-dimensional antidiagonal suspension cutting ambient dimension by `33%` (`3 * 2^s - 1 -> 2^(s+1)`).
- `erdos539_thm2C_schedule_closed_form` and `erdos539_thm2C_explicit_constants`: explicit subexponential upper-bound constant `(3 / (2 sqrt 2)) sqrt(log 2) < 0.884` (and `sqrt(log 2) < 0.833` along subsequences).

### Part II: Erdos Problem #425 (Multiplicative Sidon Sets)

For multiplicative Sidon sets `A subset {1, ..., n}` (distinct pair products `ab` with `a < b`), we eliminate the Mertens Euler product in favor of elementary harmonic numbers `H_M` via Composite-Divisor Minimality and Smooth-Part Truncation (`erdos425_smooth_part_truncation`, `erdos425_kernel_reduction`), lowering the upper-bound constant from `13.0869` (Woett 2026) to `C_new in (9.475433, 9.479900) < 9.48` (`-27.58%`, `erdos425_bracket_closure`), together with an exact continuum Kovari-Sos-Turan optimality barrier (`erdos425_continuum_kst_kernel_identity`).

## Reproducing All Verification Checks

```bash
# 1. Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get

# 2. Run forbidden-token scan, Lean 4 kernel build, #print axioms audit, and exact rational certifier
./verify.sh
```

## Repository Layout

- `Erdos539And425.lean`: Self-contained Lean 4 + Mathlib formalization (`2,137` lines, `0 sorry`).
- `verify.sh`: One-command verification script (forbidden tokens, `lake build`, `#print axioms`, Python exact certifier).
- `anc/certify_erdos539_425.py`: Pure integer/rational Python verifier (`0` floating-point operations, `6/6` planted negative controls rejected; SHA-256 `952a9b5e10c098a18adb107c4066e9f4ec64c808e97e327b8cc543477700e924`).
- `paper/main.tex` and `paper/main.pdf`: Complete 25-page manuscript.
