Formalize the verified algebraic contraction, orthoplex Gram-energy, and Motzkin SOS-gap results from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ym_orthoplex_sos_braid/` in Pure-`Init` Lean `v4.36.0` (`[]` axioms) and open a clean PR on `Foundation-0/continuum` (`feat/k-collar-orthoplex-sos`).

IMPORTANT WORKFLOW RULES (to finish cleanly within budget):
- On Turn 1, clone `Foundation-0/continuum` directly into `/tmp/continuum_kcollar_sos` (`git clone --depth 1 https://github.com/Foundation-0/continuum.git /tmp/continuum_kcollar_sos`), create branch `feat/k-collar-orthoplex-sos`, and inspect existing top-level directory layout (place our new folder cleanly under `studies/k-collar-orthoplex-sos/` or matching existing convention in `continuum`). Do NOT waste turns building scratch files outside `/tmp/continuum_kcollar_sos`.
- Serialize EVERY `lake build` and `leanchecker` call with `flock /tmp/lean_build.lock`.
- Pure `Init` Lean `v4.36.0` ONLY (`leanprover/lean4:v4.36.0`, NO Mathlib, NO `sorry`, NO `native_decide`, NO `axiom`). EVERY `theorem` in `KCollarOrthoplexSOS.lean` MUST report `does not depend on any axioms` (`[]` — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`). Keep proofs crisp and direct (`Nat`/`Int` induction, ring identities, `decide` on finite witnesses).

Source oracle already verified (`1,270/1,270` checks PASS, `3x -I` SHA-256 `65e91d3622ae97d68ee53d98ff6e8e1c9e06e54a0483ace7bfef6e0d7e060a2b`, `audit-check PASS` `0` leaks):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ym_orthoplex_sos_braid/verify_ym_orthoplex_sos.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ym_orthoplex_sos_braid/YM_ORTHOPLEX_SOS_CERT.json`

Required Pure-`Init` Lean `v4.36.0` (`[]`-axiom) theorems in `lean/KCollarOrthoplexSOS.lean`:
1. **Pillar 1 — Universal Restarted-Budget & Universal `k`-Collar Lyapunov Contractions (ALL `k >= 1`, ALL `N`, ALL `v : Nat -> Nat`):**
   - **(1a) Universal Restarted-Budget Contraction (`Nat`, denominator-cleared for ANY `p q : Nat` with `B = p/q`):**
     Define suffix sum `suffixSum v j N = sum_{k=j}^N v k`.
     Prove: if for all `j < N`, `q * suffixSum v (j + 1) N <= p * v j`, then:
     * Step inequality: `(q + p) * suffixSum v (j + 1) N <= p * suffixSum v j N`
     * Global bound (for ALL `N >= 1`): `q * (q + p)^(N - 1) * v N <= p^N * v 0`!
     * Sharp equality theorem on the integer-scaled extremal sequence (for ALL `N >= 1`, `p q : Nat`), proving the constant `(1+B)(B/(1+B))^N` cannot be improved!
   - **(1b) Universal `k`-Collar Lyapunov Contraction (ALL `k >= 1`, ALL `n : Nat`, ALL `a b : Nat` with `t = a/b`):**
     Define homogenized polynomial weights `H k a b m = sum_{r=0}^{k-1-m} a^r * b^{k-1-r}` (for `0 <= m < k`, `0` for `m >= k`) and Lyapunov functional `W k a b v j = sum_{m=0}^{k-1} H k a b m * v (j + m)`.
     * Prove the exact weight recurrence `b * H k a b m = b^k + a * H k a b (m + 1)` for ALL `k >= 1` and `m < k`!
     * Prove the exact one-step Lyapunov telescoping identity:
       `b * W k a b v (j + 1) + a * H k a b 0 * v j = a * W k a b v j + b^k * (sum_{m=1}^k v (j + m))`!
     * Prove the **UNIVERSAL `k`-collar decay theorem** (for ALL `k >= 1`, ALL `n : Nat`, ALL `a b : Nat`, ALL `v : Nat -> Nat`):
       If `b^k * (sum_{m=1}^k v (j + m)) <= a * H k a b 0 * v j` for all `j < n`, then `b^n * W k a b v n <= a^n * W k a b v 0`, and hence `b^(n + k - 1) * v (n + k - 1) <= a^n * W k a b v 0`!
     * Prove the adversarial counterexample for `k = 2` (`v 0 = b^2`, `v 1 = a*b + a^2`, `v 2 = 0`): collar condition holds, `b * v 1 > a * v 0` (plain bound `v_1 <= t v_0` FAILS for all `a, b > 0`!), while `b * v 1 <= a * W_0` holds (proving the Lyapunov prefactor is strictly necessary!).

2. **Pillar 2 — Exact Orthoplex, Simplex & Post-Orthoplex (`s = 2r + 1`) Gram-Energy Theorems:**
   - **Universal Orthoplex Pair-Count & Energy Formula (for ALL `r >= 1` and ALL `m >= 1`):**
     Prove for the `2r`-vector orthoplex `{+/- e_1, ..., +/- e_r}` that there are `2r` antipodal pairs (`dot = -1`) and `4*r*(r - 1)` orthogonal pairs (`dot = 0`), total ordered off-diagonal pairs `2r*(2r - 1) = 2r + 4*r*(r - 1)`, and for the convex kernel `g_m(u) = (1 + u)^m`, the exact energy equals `4*r*(r - 1)` for ALL `r >= 1, m >= 1`!
   - **Exact Regular Simplex (`s = r + 1`, `r = 3` in `Z^3` vertices `(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)`):**
     Prove all 12 off-diagonal inner products equal `-1` (normalized `-1/3`, matching `-1/(s-1)`), attaining exact Jensen lower bound for `(1+u)^2, (1+u)^3, (1+u)^4, u^2`.
   - **Post-Orthoplex Forced Positive Inner Product (`s = 2r + 1`):**
     * Concrete exact witnesses for `r = 2, s = 5` (5 Pythagorean unit vectors on `S^1`, `max dot = 7/25 > 0`) and `r = 3, s = 7` (orthoplex + `(2/3, 2/3, 1/3)`, `max dot = 2/3 > 0`), showing strict energy jump `E_{(1+u)^m} > 4*r*(r-1)` for `m = 2, 4, 6`!
     * Universal pigeonhole / sign-product witness for `r = 2, s = 5` (or orthoplex + any nonzero vector `v in Z^r`: at least one of `{+/- e_i}` has strictly positive dot product with `v` whenever `v != 0` — proved UNIVERSALLY for ALL `r >= 1` and ANY nonzero `v`!).

3. **Pillar 3 — Universal Motzkin Non-Negativity, Reznick Multiplier SOS Identity & Universal Not-SOS Obstruction (for ALL `x y : Int` and ALL finite SOS lists!):**
   - Define `motzkin (x y : Int) : Int := x^4 * y^2 + x^2 * y^4 - 3 * x^2 * y^2 + 1`.
   - **Universal Reznick 3-Square Multiplier Identity (for ALL `x y : Int`):**
     Prove `(x^2 + y^2) * motzkin x y = (x * y * (x^2 + y^2 - 2))^2 + (y * (x^2 - 1))^2 + (x * (y^2 - 1))^2`!
   - **Universal Motzkin Non-Negativity Corollary (for ALL `x y : Int`):**
     Prove `motzkin x y >= 0` for ALL `x y : Int` (case split `(x = 0 /\ y = 0)` where `motzkin 0 0 = 1 >= 0`, else `x^2 + y^2 > 0` and `(x^2 + y^2) * motzkin x y >= 0`)!
   - **Universal Motzkin Not-SOS Obstruction (for ALL finite lists of degree-<=3 bivariate polynomials over `Int`):**
     Represent any degree-<=3 polynomial `p(x,y)` by its 10 integer coefficients `(c00, c10, c01, c20, c11, c02, c30, c21, c12, c03)`. Prove for EVERY list `ps : List Deg3Poly`:
     If `sum_{p in ps} p^2` has the exact same coefficients as `motzkin` (all 28 degree-<=6 monomials match), then `False`!
     *(4-line algebraic proof: `[x^6]=0 => c30=0`, `[x^4]=0 => c20=0`, `[x^2]=0 => c10=0`; symmetrically `c03=c02=c01=0`; then `[x^2 y^2] = sum c11^2 >= 0 != -3`, contradiction!)*
   - **Exact Separating Moment-Matrix Witness (`H = diag(1, 2, 1, 1)`):**
     Prove `H` has Sylvester leading principal minors `1, 2, 2, 2 > 0`, `L(p^2) >= 0` for all Newton-cage polynomials `p = a + b*xy + c*x^2y + d*xy^2`, and `L(motzkin) = 1 + 1 + 1 - 3*2 = -3 < 0`!
   - **Universal Bounded-Multiplier Contrast:** Prove `(sum_{i=0}^r s^i) + (1 - s) * (sum_{i=0}^{r-1} (r - i) * s^i) = r + 1` for all `r : Nat, s : Int`.

Packaging, Verification & PR Ship:
1. Copy `verify_ym_orthoplex_sos.py` and `YM_ORTHOPLEX_SOS_CERT.json` into the study folder and re-run `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming `1,270/1,270` checks (`failures=0`) and identical cert SHA-256 across all 3 runs; remove `__pycache__`.
2. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (0 warnings/errors)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh KCollarOrthoplexSOS` (`RC=0`)
   - Check `#print axioms` on EVERY `theorem` in `KCollarOrthoplexSOS.lean` via temp file `/tmp/check_kcollar_axioms.lean` (then delete it!) confirming `N/N []` (`does not depend on any axioms`).
3. Ensure `lean/.gitignore` excludes `.lake` and `*.olean`, write `README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs like `EXP-`/`SOP-`/`LPI-`/`P656`/`P661`/`P662`/`Rank`, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths), and generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
4. Run `$HOME/.local/bin/aletheia audit-check /tmp/continuum_kcollar_sos/<study_dir> --safety-scan` confirming `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Confirm `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P656|P661|P662|TRACK" <study_dir>` returns 0 matches.
5. Commit cleanly on `feat/k-collar-orthoplex-sos`, `git push -q -u origin feat/k-collar-orthoplex-sos`, open PR on `Foundation-0/continuum` (`gh pr create` with clean technical prose), and write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kcollar_continuum_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean theorem count `N/N []`, `leanchecker --fresh RC=0`, Python `3x -I` checks + cert SHA-256, `SHA256SUMS PASS`, `audit-check PASS`, committed file list).
