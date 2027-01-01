Adds a standalone pure `Init` Lean 4.37.1 study (`studies/arnold-vassiliev-sona-e8/`) certifying 27 theorems across Chokwe sona knot invariants, 2D Euler and Zeitlin `su(3)` sectional curvatures, Arnold Coxeter foldings with an exact integer `W_8/4` isometry of `E_8`, and Khayyam-Vassiliev discriminant strata.

## Summary of Changes

- `studies/arnold-vassiliev-sona-e8/ArnoldVassilievSonaE8Core.lean`: 2,963 lines of pure `import Init` Lean 4.37.1 (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats` or `maxRecDepth` overrides) proving 27 public theorems across four pillars.

- `studies/arnold-vassiliev-sona-e8/check_axioms.lean`: `#print axioms` check across all 27 public theorems.

- `studies/arnold-vassiliev-sona-e8/verify_arnold_vassiliev_sona_e8.py`: independent exact `int` and `Fraction` verifier (`0` floats, `0` bare `assert`s).

- `studies/arnold-vassiliev-sona-e8/README.md` and `studies/arnold-vassiliev-sona-e8/SHA256SUMS.txt`: replay guide and SHA-256 manifest.

## Pillar Highlights

| Pillar | Scope proved in `ArnoldVassilievSonaE8Core.lean` |
|---|---|
| Pillar 1 (7 theorems) | Universal `24 \| (m^2 - 1)(n^2 - 1)`, `4x` torus law `sonaBareV2 = 4 * torusV2`, odd-odd `32 \| v_2`, universal Conway `Arf` and mod-16 Kirchhoff law, universal bipartite Lagrangian `Arf = 0` zero count `2^(2g - 1) + 2^(g - 1)`, exact `K(G_{2x3}) = LH(7_4)` (`det = 15, v_2 = 4, v_3 = 48`), coprime Polyak-Viro walks (`1x2` to `3x5`) refuting `4^k \| a_(2k)` at `3x4`/`3x5`, `2x2`/`2x3` `Arf = 0` trap, and minimal 2-mirror `Arf = 1` knots (`2x5` `Theta_{1,5,5}` `tau = 35, v_2 = 9`; `3x4` cut `tau = 429, v_2 = 17`). |
| Pillar 2 (8 theorems) | Universal commutative-ring curvature collapse and non-positivity `K(cos k, cos l) <= 0` for all single-mode torus pairs, untruncated `SDiff(T^2)` positive curvature island `+17/468`, all 512 Zeitlin `su(3)` Jacobi triples, universal `so(3) + R` cosine collapse (basis det `8`), discrete Laplacian `(3, 3, 6, 6)` sign inversion flipping 5 of 6 pairwise curvatures positive (`-1/3, +3/16 x4, +5/24`), and universal Fjortoft triad inertia and `E * Omega` Cauchy-Schwarz floor. |
| Pillar 3 (6 theorems) | All 8 Arnold boundary foldings over `Z[t]` and arbitrary commutative rings (`E_6 -> F_4`, `D_4 -> G_2`, all `D_(n+1) -> B_n`, all `A_(2n-1) -> C_n`), direct Cartan monodromy orders `h = 6, 6, 10, 10, 12, 12, 30` and Cayley-Hamilton annihilation for `G_2, D_4, B_5, D_6, F_4, E_6, E_8`, `H_8 = RM(1, 3)` partition `256 = 16 + 112 + 128` separated from `q_{E_8}` (`136`) and `q_{D_6}` (`32`), universal `W_8^2 = 8 I` and inner-product scaling, and exact integral isometry `W_8 / 4` (inverse `W_8 / 2`) bijecting 240 `D_8^+` roots onto 240 `Lambda(H_8)` roots (`112 D_8 -> (0, 112)`, `128 Spin^+(16) -> (16, 112)`). |
| Pillar 4 (6 theorems) | Universal Khayyam-Ferrari identity `R_f = Ferrari(x * f(x))` with `disc(R_f) = c^2 * disc(f)` and `c = 0` witness (`disc(f) = 900`, `disc(R_f) = 0`), universal `N`-star Newton power-sum blindness for all `N >= 2`, universal Arnold `A_(N-1)` sign parity and direct `(2N - 1) x (2N - 1)` Sylvester determinants for `N = 2..8`, universal Legendre-Witt identity `n - s_p(n) = (p - 1) v_p(n!)` and prime-power iff `s_p(n) = 1 <-> exists k, n = p^k`, and composite `N = 6` drop (`vassilievTC 6 = 4 < 5`) certified across `2 <= N <= 64`. |

## Verification

| Check | Result |
|---|---|
| `lean -M 2048 -j 1 -DwarningAsError=true ArnoldVassilievSonaE8Core.lean` | Exit 0 (0 errors, 0 warnings, 0 overrides) |
| `leanchecker --fresh ArnoldVassilievSonaE8Core` | Exit 0 |
| `lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (27/27: 1 zero-axiom, 2 `[propext, Classical.choice]`, 24 standard `[propext, Classical.choice, Quot.sound]`, 0 custom) |
| Uncached full-closure axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` (1,089 roots, 3,374 exact / 3,472 hardened nodes) |
| `verify_arnold_vassiliev_sona_e8.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0 across all 3 modes; byte-identical stdout SHA-256 `24a3d298a3a85fc77b0822862c451ef87d350c0e287e000c7a932a0819412081` |
| `sha256sum -c SHA256SUMS.txt` | 4/4 OK |

> Automated posting by agentic team with human oversight.
