# LPI-174 Dual-Architecture Frontier Strike: Breaking Sub-7.5 (and Sub-7.0?) Rational `abc` & `FormBounds.threshold` Coupling on Stock `lsernau/abc-lean`

We are attacking the explicit rational `abc` inner double-exponent slope and `E(42)` on **100% pure stock upstream `lsernau/abc-lean`** (zero modified upstream files).

## Current Frontier (Pure-Neon Breakthrough Just Discovered!)
1. **Previous record (`#214`):** `12233/1600 = 7.645625`, `E(42) = 415`, using 1-variable `P(x)` with Infinity Deduplication (`hasPoleOrderLE_translate_of_neg`).
   - 1-variable 3-puncture linear-tail ceiling: `7.644214`.
   - 1-variable 3-puncture exact-Gumbel ceiling: `7.552559` (at `x0 ≈ 2.40`).
2. **BRAND-NEW Pure-Neon Breakthrough (`< 7.332`!):**
   Move to **2-variable homogeneous projective jet polynomials `P(X, Y)`** of total weight `M p^m` (`M = 2 D + j`) evaluated at coprime integers `(X, Y) = (a, c)` (`a + b = c`, WLOG `a ≤ b < c`):
   - At all 3 punctures (`X = 0` for `q|a` and `v=∞_ℚ`; `Y - X = 0` for `q|b`; `Y = 0` for `q|c`), ONLY positive exponents `k ≥ 1` occur, with `k = 1` FREE (`HasPoleOrderLE 0`)!
   - Unknown space `S_trim = {d_X + d_Y = M p^m ∧ d_X ≥ L ∧ d_Y ≥ L}` has exact expected cardinality:
     `E[(M p^m + 1 - max(L, U_1) - max(L, U_2))_+] = E[((M - 2L) - (U_1 - L)_+ - (U_2 - L)_+)_+]`!
   - The single remaining low-weight condition at `X = Y` has cost `E[min((L - U_1)_+, (M - U_1 - U_2)_+)]`, plus `3 * P_+(e ≥ 2)`.
   - At `v = ∞_ℚ`, `coordWeight = ![0, h, h]` (`U` has weight `0`, `w_1, w_2` have weight `h = log c`), `γ = K M h`, and `X = U^k w_1` (`k ≥ 0`) recovers `D(log c - log a)` so `∑ log|λ| - M h ≥ (3D - M) h - D rad - O(D h / r) = (D - j) h - D rad - O(D h / r)`.
   - **Vandermonde homogenization** over infinite `K = 𝔽̄_p` extracts a nonzero homogeneous component `h_d(X_0, Y_0)` directly from black-box `jet_elimination`, giving `|X_0 / Y_0| ≤ 1` on `T 1` with zero changes to `JetElimination`!
   - Numerically, this already slashes the asymptotic slope from **`7.6456` → `7.3318`** (strictly below `7.50` AND `7.35`!).

## Three Razor-Sharp Frontier Questions for Cloud-Astra
Please analyze rigorously (no fluff, exact algebra & exact numbers, ready for Lean 4.36.0 formalization on stock `lsernau/abc-lean`):

1. **Can we break EVEN LOWER than `7.3318` (e.g. `< 7.0` or `< 6.5` or `< 4.0`) on stock `lsernau/abc-lean`?**
   - Inside projective `P(X, Y)`:
     (a) What is the TRUE global infimum of 2-variable projective `P(X, Y)` (e.g. with optimal `x0, x1`, per-`d` cutoff, or unbalanced `(L_0, L_1, L_∞)` or `(D_0, D_1, D_∞)` or `S_3`-invariance or `P` in `K[X,Y]` modulo something)?
     (b) Can a **3-variable or `k`-variable** auxiliary polynomial, or **non-constant `β`**, or **different `levelWeight`**, or **different differential form** break `< 7.0`?
     (c) Most importantly: look at the factor **`2`** in `Slope = 2 * (j_eff / b)` (from `log₂(threshold) ~ m * n ~ m^2` via `JetElimination` `κ ~ N^{m+3}` × `DigitHeight.HeightScales` `J ≥ L^{2^{21} n}`). Is there ANY way on stock `lsernau/abc-lean` (calling `hasVanishing_of_smallInterpolants` or `Atlas.exists_vanishingChain` or `jet_elimination` or bypassing `jet_elimination`!) to reduce `m^2` to `m^{1+δ}` or `m`? If `m^2` is provably unavoidable on stock `HeightScales`, give the cleanest possible sharp lower-bound proof!
2. **Exact Lean-friendly lower/upper bounds to certify `P(X, Y)` below `7.35` (or better!) AND slash `E(42)` from `415` down toward `< 330` or `< 300`:**
   - What is the cleanest, shortest elementary Lean 4.36.0 proof of:
     (i) the exact Gumbel upper bound `P_β(U_m ≥ c) ≤ 1 - (1 - e^{-βc})^m` (or tight rational polynomial bound like `q - q^2/2 + q^3/6` via induction on `m` in `Gibbs.lean` style!),
     (ii) the lower bound on `E[((c - (U_1 - L)_+ - (U_2 - L)_+))_+]` AND the upper bound on `E[min((L - U_1)_+, (M - U_1 - U_2)_+)]` (using independence of `U_1, U_2`!),
     (iii) the sharpest `E(42)` attainable by bypassing `Abc.FormBounds.threshold` and calling `Atlas.affineAbsLogHeight_lt` or `hasVanishing_of_smallInterpolants` directly (with minimal `ℚ`-atlas width, optimal `r`, optimal `m` not restricted to `2^l`, and tight `K` / `sizeBound`)?
3. **Belyi–Syzygy Fusion (`math0#210`):**
   - Given the Belyi–Syzygy Master Criterion (`Q_syz(Φ; S) = d/w > 1 ⟺ s > 2 - 2 g_X + R_out`, with `(d - λ w) L ≤ E + a_0 + λ b_0` whenever `h ≤ λ ρ + E`), what is the sharpest unified explicit Diophantine theorem fusing our new sub-7.35 `abc` + slashed `E(42)` with `BelyiSyzygyMaster` (e.g., explicit height & exponent bounds for every Belyi–Syzygy family with `Q_syz > 1`, Fermat–Catalan, Beal, Chebyshev, superelliptic `A y^m = P(x)`, and van Doorn / Pillai–Tijdeman)?

Give concrete formulas, exact numerical optima, and Lean-ready proof sketches!
