# Wave 1A: Pure-Init Lean 4 Formalization of Door 1 (4D Tusi Global Weighted-SOS Simplex + 3+1 / 2+2 Strata)

## Objective
Formalize Door 1 of our historical operator study (`verify_unopened_historical_doors.py`, `door1()`) in pure-`Init` Lean 4 (ZERO Mathlib, ZERO `sorry`, `[]` axioms, `lake build` + `$HOME/.local/bin/leanchecker --fresh` `RC=0`), inside a clean git worktree branched from `origin/feat/trace-one-gram-moment-envelope` of `Foundation-0/continuum` (PR #96).

## Step 1: Worktree Setup & Inspect Existing Package
1. Create a clean disk worktree (NOT `/tmp`):
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum fetch origin feat/trace-one-gram-moment-envelope
   git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree add -B feat/trace-one-gram-moment-envelope [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean origin/feat/trace-one-gram-moment-envelope
   ```
   (If the local branch name is already checked out elsewhere, use `git worktree add --detach` or a local tracking branch `feat/trace-one-gram-moment-envelope-door1` and leave the commit ready to push to `origin feat/trace-one-gram-moment-envelope`.)
2. Read the existing Lean package under:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean/studies/trace-one-gram-moment-envelope/lean/`
   (`lean-toolchain`, `lakefile.toml`, `TraceOneGram.lean`, `TraceOneGram/Envelope.lean`, `VerifyAxioms.lean`).
3. Read Door 1 (lines 200-275) of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/verify_unopened_historical_doors.py` and Door 1 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ASTRA_UNOPENED_DOORS_STUDY.md` to ensure 100% exact sign and coefficient parity.

## Step 2: Formalize `TraceOneGram/Tusi4DSimplex.lean` (Pure `Init`, `[]` Axioms)
Create `studies/trace-one-gram-moment-envelope/lean/TraceOneGram/Tusi4DSimplex.lean` using ONLY pure `Init` (`Int` arithmetic, ZERO Mathlib, ZERO `Classical.choice`, ZERO `propext`, ZERO `Quot.sound` — verify `#print axioms` prints `does not depend on any axioms` for EVERY main theorem!).

Prove ALL of the following exact theorems over `Int` (cleared denominators, so zero division and zero `Rat`/`Real` axiom leakage):

1. **Global 4D Tusi Weighted-SOS Simplex Identity (`tusi4d_weighted_sos_identity`):**
   For ALL `a b c d : Int`, letting `S = a + b + c + d`, `P = a + b`, `Q = c + d`:
   ```
   S^4 - 256 * a * b * c * d =
     (P - Q)^2 * (S^2 + 4 * P * Q) + 16 * (a - b)^2 * Q^2 + 64 * a * b * (c - d)^2
   ```
2. **Global Nonnegativity on the Nonnegative Orthant / 4D Simplex (`tusi4d_simplex_nonneg`):**
   For ALL `a b c d : Int` with `0 <= a`, `0 <= b`, `0 <= c`, `0 <= d`:
   ```
   256 * a * b * c * d <= (a + b + c + d)^4
   ```
3. **Exact Unique-Apex Equality Characterization (`tusi4d_simplex_eq_iff`):**
   For ALL `a b c d : Int` with `0 <= a`, `0 <= b`, `0 <= c`, `0 <= d`:
   ```
   (a + b + c + d)^4 = 256 * a * b * c * d <-> (a = b /\ b = c /\ c = d)
   ```
   (Handle the `Q = 0` boundary case cleanly: if `Q = 0` then `c = 0 /\ d = 0`, so `S = P`, `(P-0)^2 * P^2 = 0 -> P = 0 -> a = 0 /\ b = 0`; if `Q > 0` then `(P-Q)^2 * (S^2+4PQ) = 0 -> P = Q > 0`, `16*(a-b)^2*Q^2 = 0 -> a = b`, hence `a*b > 0`, hence `64*a*b*(c-d)^2 = 0 -> c = d`, hence `a = b = c = d`.)
4. **Exact Centered-to-Elementary Translation (`centered_elementary_translation_int`):**
   Let `S = a + b + c + d`, centered integer coordinates `xa = 4*a - S`, `xb = 4*b - S`, `xc = 4*c - S`, `xd = 4*d - S` (prove `xa + xb + xc + xd = 0`).
   Define `Q2 = -(xa*xb + xa*xc + xa*xd + xb*xc + xb*xd + xc*xd)`, `D3 = xa*xb*xc + xa*xb*xd + xa*xc*xd + xb*xc*xd`, `H4 = xa*xb*xc*xd`.
   Prove the exact integer-cleared translations for `e2, e3, e4` matching `verify_unopened_historical_doors.py`:
   - `16 * e2(a,b,c,d) = 6 * S^2 - Q2`
   - `64 * e3(a,b,c,d) = 4 * S^3 - 2 * S * Q2 + D3`
   - `256 * e4(a,b,c,d) = S^4 - S^2 * Q2 + S * D3 + H4`
   And prove the exact **Quartic Discriminant = Squared Vandermonde Identity (`quartic_disc_eq_vandermonde_sq`)**:
   ```
   (4*Q2^3*D3^2 - 27*D3^4) + (16*Q2^4 - 144*Q2*D3^2)*H4 - 128*Q2^2*H4^2 + 256*H4^3
     = ((xa - xb)*(xa - xc)*(xa - xd)*(xb - xc)*(xb - xd)*(xc - xd))^2
   ```
5. **Exact `2+2` Balanced-Pair Stratum & `3+1` Triple-Root Stratum Identities + Collision Separation (`stratum_2plus2_identity`, `stratum_3plus1_identity`, `stratum_collision_iff_apex`, `stratum_discriminant_cubics`):**
   - For the `2+2` stratum (`a = m + t, b = m + t, c = m - t, d = m - t`, so `S = 4*m`):
     Prove `m^4 - a*b*c*d = t^2 * (2*m^2 - t^2)` (exact polynomial `[2, 0, -1]` in `(m, t)` and matching `verify_unopened_historical_doors.py` signs/variables!) AND prove `D3 = 0`, `Q2 = 32*t^2` (check exact `4*a - S = 4*t` scaling!), and `quartic_disc = 0` (double roots!).
   - For the `3+1` stratum (`a = m + t, b = m + t, c = m + t, d = m - 3*t`, so `S = 4*m`):
     Prove `m^4 - a*b*c*d = t^2 * (6*m^2 + 8*m*t + 3*t^2)` (verify exact sign convention against `verify_unopened_historical_doors.py` — also prove the `a = m - t, d = m + 3*t` orientation if used there!) AND prove the exact `3+1` vs `2+2` invariant separation (`D3 = 0` on `2+2`, whereas `D3 = -512 * t^3` on `3+1`, so the two singular strata intersect in centered invariant space `(Q2, D3, H4)` IF AND ONLY IF `t = 0`, i.e., the unique equilateral apex `a = b = c = d`!).
   - Also prove the exact integer-cleared `3+1` cubic discriminant collision polynomial (`[2, 0, 1]` vs `[6, 8, -3]` from `verify_unopened_historical_doors.py` — inspect lines 228-275 of `verify_unopened_historical_doors.py` first so you formalize the EXACT theorem Astra proved in Python!).

## Step 3: Wire Into Package & Verify Strictly
1. Import `TraceOneGram.Tusi4DSimplex` in `studies/trace-one-gram-moment-envelope/lean/TraceOneGram.lean`.
2. Add `#print axioms` checks for ALL new main theorems in `studies/trace-one-gram-moment-envelope/lean/VerifyAxioms.lean`.
3. Run:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean/studies/trace-one-gram-moment-envelope/lean
   lake build
   lake env lean VerifyAxioms.lean
   $HOME/.local/bin/leanchecker --fresh TraceOneGram TraceOneGram.Tusi4DSimplex
   ```
   (Verify exact module invocation for `leanchecker --fresh` with `LEAN_PATH=$(lake env printenv LEAN_PATH)` so exit code is strictly `0`!)
4. Confirm ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `native_decide`, and EVERY theorem depends on `[]` (no axioms at all!).
5. Update `studies/trace-one-gram-moment-envelope/README.md` (briefly documenting the new `Tusi4DSimplex.lean` module and its exact verified theorems — apply crisp, direct research prose, ZERO internal IDs like `LPI-*`, `SOP-*`, `Track S*`, ZERO `/home/` paths, ZERO private repo references!).
6. Run the hygiene auditor:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean/studies/trace-one-gram-moment-envelope/README.md \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean/studies/trace-one-gram-moment-envelope/lean/TraceOneGram/Tusi4DSimplex.lean
   ```
   Confirm `ok=True`!
7. Commit cleanly in the worktree (`git add ... && git commit -m "..."`). Do NOT push and do NOT delete the worktree (the coordinator will review the diff, push, and clean up the worktree).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/RECEIPT_WAVE1A_LEAN.md` (`<=18` lines) containing:
- Exact commit SHA in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_door1_lean`
- File paths + SHA-256 hashes of `Tusi4DSimplex.lean`, `VerifyAxioms.lean`, `README.md`
- Exact count of theorems proved, `#print axioms` verdict (`[]` for all), `lake build` RC, `leanchecker --fresh` RC, and `audit_hygiene.py` verdict.
