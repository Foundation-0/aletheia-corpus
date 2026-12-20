# Task: Pure-`Init` Lean 4 Formalization of `LPI-195` + `LPI-197` (DAZE Quantitative Correction Wall, Marked-Domino Totient Bridge, and Hypersphere-Wallis Ratio)

Stage a clean, zero-`sorry`, zero-Mathlib Pure-`Init` Lean 4.36.0 formalization for `Foundation-0/math0` capturing the three unconditionally proved exact results from `LPI-195` and `LPI-197` (with strict Law-4 scope discipline: DO NOT claim RH, DO NOT claim DAZE nonzero physical mode closure, DO NOT claim odd-zeta `ℚ·π^ℤ` closure!).

## Context to Inspect First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_1218_artifact3/RECEIPT_DAZE_ARTIFACT3.md` and `DAZE_ARTIFACT3_BEDROCK_ANALYSIS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_1218_artifact3/RECEIPT_LPI197_DAZE_PI_BRIDGE.md` and `DAZE_PI_UNITARY_BRIDGE_ANALYSIS.md`
3. Check existing `Foundation-0/math0` files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/results/` (especially `oeis-a092054` and any `daze*` directories) so our new directory & theorems have ZERO duplication and clean cross-links.

## Target Mathematical Theorems (Pure-`Init` Lean 4.36.0, ZERO Mathlib, ONLY `[propext, Quot.sound]` or `[]` axioms where possible!)
1. **DAZE Quantitative Correction Lower Bound (`LPI-195`, abstract normed/metric & exact-$\mathbb{Q}$ triangle-inequality formulation):**
   - Formalize the exact triangle-inequality obstruction behind $\|(I - V_X\Theta_X)a_X - e_{\mathrm{last}}\Phi_X\| \ge 1 - k_\sigma - |\Phi_X|$ over an abstract normed/semi-normed algebraic structure (or exact rational/ordered-ring norm axioms): if $\|a_X\| \ge 1$, $\|V_X\Theta_X a_X\| \le k_\sigma \|a_X\|$ with $k_\sigma < 1$, and $\|e_{\mathrm{last}}\Phi_X\| = |\Phi_X|$, then the residual norm satisfies $\|r\| \ge (1 - k_\sigma) - |\Phi_X|$, and specifically whenever $|\Phi_X| < 1 - k_\sigma$ (in particular as $\Phi_X \to 0$ at any hypothetical strict-right zero), the residual is **strictly positive** (`> 0`).
   - Also formalize the concrete exact-$\mathbb{Q}$ witness instances matching `verify_daze_artifact3.py`.
2. **Marked-Domino Coprime-Start Totient Bridge (`LPI-195`, Steelman Repair of Arrow 2):**
   - Formalize Fibonacci / Pascal shallow-diagonal identity $\sum_{k=0}^{\lfloor m/2 \rfloor} \binom{m-k}{k} = F_{m+1}$ (`Nat`, universally quantified $\forall m$!).
   - Formalize the explicit combinatorial steelman repair for Arrow 2: in words of length $n+1$ over $\{1, 2\}$ with exactly one marked domino of length $2$ starting at position $j \in \{0, \dots, n-1\}$, the count of valid start positions with $\gcd(j, n) = 1$ (or `1 ≤ j ≤ n` with `Nat.gcd j n = 1`) equals Euler's totient $\varphi(n)$ — universally quantified $\forall n \ge 1$!
   - Also prove the exact Dirichlet convolution identity $\sum_{d \mid n} \varphi(d) = n$ or finite Möbius-totient identity (check cleanest Pure-`Init` proof!).
3. **Hypersphere-Wallis Universal-$\pi$ Ratio Identities (`LPI-197`):**
   - Define the exact rational sequences `evenSphereRatio m = (m * choose (2*m) m) / 4^m` and `oddSphereRatioPiCoeff m = 4^m / choose (2*m) m` (clearing denominators in `Nat`/`Int` so statements are exact, universally quantified $\forall m \ge 1$!).
   - Prove universally quantified $\forall m \ge 1$:
     - **Product Recurrence (Exact Cancellation):** `evenSphereRatio m * oddSphereRatioPiCoeff m = m` (corresponding to $(\omega_{2m-1}/\omega_{2m}) \cdot (\omega_{2m}/\omega_{2m+1}) = m/\pi$, exact universal $1/\pi$ denominator!).
     - **Exact Wallis Closed-Form Quotient:** `(evenSphereRatio m) / (oddSphereRatioPiCoeff m) = m * (choose (2*m) m)^2 / 16^m` and exact Wallis recurrence relation linking to `W(2m) = 16^m / ((2m+1) * choose (2*m) m^2)` (cross-referencing `oeis-a092054` without duplicating its proofs).
     - **Exact 6-vs-5 Dyadic Threshold Companion? No — keep this PR laser-focused on DAZE + Universal-$\pi$!**

## Staging & Verification
1. Create a fresh staging clone at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_daze_pi_wall_lean/repo` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` (fetched to latest `origin/main`), branch `feat/daze-correction-wall-marked-domino-and-sphere-wallis-lean`.
2. Place package under `results/daze-correction-wall-sphere-wallis/` with `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `DazePiWall.lean` (and cleanly split submodules if helpful), `README.md` (clear Law-4 scope table: what is proved vs what remains open/obstructed), and an exact-$\mathbb{Q}$ verifier `verify_daze_pi_wall.py` (0 floats, 0 bare asserts).
3. Run:
   - `lake build` (0 errors, 0 warnings, 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `set_option` relaxations)
   - `$HOME/.local/bin/leanchecker --fresh` (RC=0!)
   - `#print axioms` on EVERY main theorem (record exact axiom sets; aim for `[]` or `[propext, Quot.sound]`, zero `Classical.choice` if avoidable!)
   - `3× R4` on `verify_daze_pi_wall.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, identical stdout SHA-256)
   - Hygiene grep (0 internal IDs, 0 `/home/<user>` paths, 0 model names).
4. Commit cleanly with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`). **Do NOT push or open a PR yet** — coordinator will run blinded cross-family audit first!

## Receipt
Write a `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_1218_artifact3/RECEIPT_MATH0_DAZE_PI_LEAN.md` with branch, commit SHA, theorem count, exact `#print axioms`, `leanchecker --fresh` RC, and `3× R4` SHA-256.
