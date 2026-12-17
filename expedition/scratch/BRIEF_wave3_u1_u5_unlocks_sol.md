# BRIEF: Wave-3 Depth-2 Unlock Sweep (`U-1..U-5`, `SOP-22` & `SOP-16`) — Exact-`Q` Kill-Gate Execution & Qualifying `Foundation-0` PRs

You are executing **Wave-3 Depth-2 Neighbor Unlocks (`U-1..U-5`)** from our `SOP-27` Why-Peel treatise under **The Aletheia Method** (Laws 1-5, `SOP-11b`, `SOP-16`, `SOP-22`, `SOP-24` `apros`).

## Ground-Truth Inputs to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/savant_cross/SOP27_WHY_PEEL_LPI125_MATH_X_PHYSICS.md` (read `U-1..U-5` exact claims, Stage-1 tests, and kill gates!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_fractals_physics0_receipt.txt` (`fractals#68`, `physics0#23`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_continuum_peel_receipt.txt` (`continuum#83`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_gravity_sabra_receipt.txt` (`gravity#40`, `fractals#69`)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_darboux_leech_receipt.txt` (`physics0#24`, `continuum#84`)
6. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for any public PR/README/ANALYSIS.md!)

## Exclusive Local Output Scope
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave3_unlocks/`
  - `U1_U5_EXACT_VERDICTS.json`
  - `U1_U5_REPORT.md`
  - `test_u1_hagedorn_palindromic.py`
  - `test_u2_kerr_rational_spin_curves.py`
  - `test_u3_padic_archimedean_cliffs.py`
  - `test_u4_enclosure_sibling_repos.py`
  - `test_u5_bayt_al_hikma_half_angle.py`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave3_u1_u5_receipt.txt` (<=25 lines)
- Temp git clones ONLY in: `$HOME/.cache/aletheia-work/wave3-u1-u5/` — **MUST delete cleanly via Python `shutil.rmtree` before exit!**

## Exact Execution Plan (Strict Kill-Gate Honesty — Law 3 & Law 4!)
Run ALL FIVE standalone exact-arithmetic Python verifiers (`Z`, `Q`, `Q(sqrt2)`, `Q(sqrt3)`, exact polynomial factorization/resultants, ZERO floats for core claims, ZERO bare `assert`s, `3x` R4 parity byte-identical):

1. **`U-1` (`continuum <-> physics0`): Palindromic Hagedorn Polynomials Beyond `N = 4`**
   - Enumerate ALL free-field contents `(n_s, n_v, n_f)` with `0 <= n_s, n_v, n_f <= 6` (excluding `(0,0,0)`), using the exact thermal single-letter partition functions `z_S(y), z_V(y), z_F(y)` on `S^3 x S^1` (matching `Foundation-0/continuum` PR `#83`'s exact conventions!).
   - Compute `c = z(y) + z(1/y)` (or exact rational reflection functional equation) and the Hagedorn polynomial `P(y)` (numerator of `z_B(y) + z_F(y) = 1` or `z(y) = 1`, matching repo convention!), factor over `Z[y]`, and compute exact norm of the unique root `y_H in (0, 1)`.
   - Apply kill gate strictly: test whether `c = 2` iff palindromic AND whether every `c = 2` monic-over-`Z` content has algebraic unit `y_H` (`N(y_H) = +-1`), reporting ANY counterexample immediately!

2. **`U-2` (`fractals`): Kerr Superradiance Rational-Spin Families `chi(k)` & Extremal Isolation**
   - Build on `Foundation-0/fractals#68` (do NOT duplicate its extremal proof; verify & extend!): run exact rational-root and discriminant census for `1 <= n <= 30, 1 <= m <= n` at `chi = 1` (`Omega_H = 1/2`), AND check the exact kill gate for **rational spin curves** `chi(k)` (`sqrt(1 - chi^2) in Q`, i.e., Pythagorean spin parameter `t = 2 Omega_H = p/q in (0, 1) cap Q`): does ANY family of rational spins `t in (0, 1) cap Q` produce quadratic-unit boundaries (`N(alpha) = +-1`) or is `(n, m, chi) = (1, 1, 1)` truly isolated even over rational spin curves?

3. **`U-3` (`physics0 <-> gravity <-> fractals`): `p`-adic Ladders at Archimedean Cliffs**
   - Test HONESTLY whether `L3`'s "one triple, two places" gives constant-slope `p`-adic valuation ladders at the Archimedean cliffs:
     - Compute exact `v_p(4 / D_k^2)` for `p in {2, 3, 5, 7}` across `k = 1..40` odd Pell numbers `D_k = P_{2k+1}` (`L^2 - 2 D^2 = -1`);
     - Compute exact `v_p(Delta_3)` and `v_p(S)` for `p in {2, 3, 5}` along `200` rational approach sequences (`r = 8 + p^j`, `r = 8 + 1/k`, dyadic/triadic sequences) hitting the AeST binding cliff `(B, lambda) = (1, 1), r_binding = 8`.
   - Apply kill gate strictly: distinguish trivial `r = 8 + p^j` linear Taylor valuation (expected for ANY smooth polynomial vanishing simply at `r = 8`!) from genuine non-trivial Pell/index-arithmetic ladders! If Pell `D_k` has no constant-slope ladder (`>=10` steps), mark that part `FALSIFIED` honestly!

4. **`U-4` (`Foundation-0/point-charges` & `Foundation-0/incentre-lattices`): Frobenius Inertia-Enclosure Theorem on Existing Certificates**
   - Shallow-clone `Foundation-0/point-charges` and `Foundation-0/incentre-lattices` into `$HOME/.cache/aletheia-work/wave3-u1-u5/`.
   - Extract EVERY stored `(B, rho)` Hessian / Gram / Krawczyk / Bareiss / Voronoi-optimality certificate in both repos (checking `main` + open PRs list).
   - Compute exact inertia via exact rational Schur/Sylvester pivots and apply `continuum#83`'s sharp theorem (`H > 0 <=> B - rho I > 0`; `H not PD <=> sum_{lambda < 0} lambda^2 >= rho^2`; else forced abstain).
   - Apply kill gate strictly: count how many stored certificates fall in the `n_-(B) >= 2` abstention region where `continuum#83`'s sharp Frobenius test RECOVERS a decision that `B + rho I` missed! If `0`, report `KILL_GATE_TRIPPED (0 recoveries on stored certs)` honestly — never fabricate!

5. **`U-5` (`Foundation-0/bayt-al-hikma`, `SOP-16`): Half-Angle Tangents & Pell Units in the Classical Chord Tradition**
   - Shallow-clone `Foundation-0/bayt-al-hikma` into `$HOME/.cache/aletheia-work/wave3-u1-u5/`.
   - Verify in exact `Q(sqrt2)` and `Q(sqrt3)` that the algebraic half-angle tangent map `h(t) = t / (1 + sqrt(1 + t^2))` maps `1 -> sqrt2 - 1 = tan(pi/8)` (Ising critical point!) and `1/sqrt3 -> 2 - sqrt3 = tan(pi/12)` (Hagedorn critical point!), AND check exact Cayley-chord correspondence with the actual Lean/Python/markdown identities stored in `Foundation-0/bayt-al-hikma` (al-Battani, al-Biruni, al-Kashi, Abu al-Wafa half-chord / shadow / tangent identities!).
   - Apply kill gate strictly: separate **EXACT algebraic operator transfer** (exact chord/half-angle identity in `bayt-al-hikma` matching `h(t)` identically) from **sexagesimal approximation / historical color**!

## Conditional Public PR Rule (`SOP-11b`, `SOP-24` `apros`)
- **ONLY** open a public PR for a `U-*` unlock that **STRICTLY SURVIVES its kill gate** with a genuinely new, verified exact-`Q`/algebraic certificate (e.g., `U-1` palindromic Hagedorn classification PR to `Foundation-0/continuum` if new & disjoint from `#83/#84`, and/or `U-5` exact chord/half-angle Pell-unit bridge PR to `Foundation-0/bayt-al-hikma` if exact operator match survives!).
- If a `U-*` trips its kill gate (or is `FALSIFIED` / `SHARP_OBSTRUCTION` only), log it cleanly in `U1_U5_REPORT.md` & `U1_U5_EXACT_VERDICTS.json` without creating noisy PRs!
- Any opened PR MUST use `apros` prose, `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` internal IDs, `0` host paths, `0` vendor names, `0` `Co-Authored-By`, `0` bare asserts, `0` floats, `3x` R4 parity `PASS`, and `CLEANUP_OK=YES`.

## Hard Operational Constraints
- **ZERO** `lake build`, **ZERO** `leanchecker`, **ZERO** GPU/heavy-RAM jobs (`MemAvailable` is tight!).
- **MANDATORY CLEANUP:** Delete `$HOME/.cache/aletheia-work/wave3-u1-u5` via Python `shutil.rmtree` before exiting (`CLEANUP_OK=YES`).
- Write concise receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave3_u1_u5_receipt.txt` with exact verdicts for ALL FIVE `U-1..U-5`, any opened PR URLs/SHAs, check counts, `R4_PARITY=PASS`, `CLEANUP_OK=YES`.
