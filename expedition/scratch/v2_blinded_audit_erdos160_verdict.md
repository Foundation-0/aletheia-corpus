**VERDICT_160_ASYMPTOTIC:** PASS_WITH_MINOR_FIX
**VERDICT_160_FINITE:** PASS
**VERDICT_107:** PASS (spot-checked only)
**MINIMAL_COUNTEREXAMPLE_OR_GAP:** No counterexample and no mathematical gap found. The most significant defect is a wording problem in `colouring.md:105`. It says "each logarithm floor is O(1+log q)". That is true of the *value*, which is at most about log₂q ≈ n/λ. Read as a bit cost, it would make each block cost O(n²/λ) and the total O(n¹⁴/λ), which breaks the 13/14 exponent. The claimed O(n log n) bits per block needs the value bound, which gives O(log log q) = O(log n) bits per floor. This is repairable with a one-line rewording and is not fatal.
**JOINT_PR_READINESS:** READY, but only after someone replays `verify.py` (see the second-to-last bullet; I could not run code in this session).

**colouring.md: the colour map (a)**
- L53–59: the units step is sound. Equal `x mod 6` makes s∈{1,2,3} divide x_b−x_a. q = 1+6·2^k is coprime to 6, so v ≡ d (mod q). Both |x_c−x_a| and |(c−a)v| are below q/4, so congruence gives equality.
- L59: the interleaved and nested pair patterns force the interpolated digit to lie in [0,q), so there is no carry there.
- L61, the adjacent-pair wrap case: I checked r+w = v+1 and max(r,w) ∈ [v/2, v]. The ratio (z+v)/z lies in [2,3], so the log₂ floors differ by 1 or 2, which is nonzero mod 3. Reflection in q−1 keeps `x mod 6` because q−1 ≡ 0 (mod 6), and it swaps the two boundary labels. Correct.
- L63: subtracting the digits and dividing by q gives an exact quotient progression with step (d−v)/q. Only the indicated positions are carried forward. The sum of squared digits is a quadratic with a positive leading term, so no triple can share a colour, the pairs (0,1)(2,3) and (0,2)(1,3) are impossible, and only outer=outer, inner=inner survives. Correct.
- L67–77: each digit is near at most 3 of the n shifted grids, so the minimising shift has at most 3m near-grid digits. At the coordinate where |Δ| = W ∈ (L/2, L], the floor shifts by 2 to 4, which is nonzero mod 8. Equal colours then force Hamming distance > 4m, so more than m coordinates have |Δ_r| > L/(4n). Verified.
- L81–96: there are n+1 cuts spaced 8L apart and n coordinates, so a safe cut exists. The outer segments of length ≤ L stay inside one safe interval. G = c·(2/9)ΣΔ² is exact, from y₀²+y₃²−y₁²−y₂² = 4u². ⌊G_i⌋ ≥ 2c_i because 2c_i is an integer at most G_i, so the 2m margin holds. Suggest stating that step explicitly.
- L102–115: the first record bounds the in-pair gap below L/(100n²), even when it is the inner pair that records it. Cells are 4L wide and P−4L > L, so both digits sit in the same actual cell. Inner extrapolation keeps positivity, since 2d₁−d₂ > 0. The four blocks therefore have the same safe cuts, and the inner minimiser lifts affinely, because a cell containing 8jL makes cut j unsafe. Then G < 288/(10⁴n) < 1, which contradicts the forced difference of more than 1. Sound.
- L17–43, the list lemma: |X|+|Y| ≤ M+m−Σ(b−a) ≤ M−m holds. The ratio x/(M−y) ≤ 1−1/K, ⌈·⌉ ≤ 2·, and the bounds e^{−6t²} and exp(−(e/2)^t) all hold, and the union over 2K^m inputs goes to 0. The two-way edge contradiction is valid. |T(v)| ≤ 16Kt.

**colouring.md: parameters and comparison (b, c)**
- L119: |T| = Θ(n⁵·√(n¹²λ log n)) = O(n¹¹λ). Records cost O(n¹²λ²) bits per scale. There are O(n/λ) scales at O(m log n) each, giving O(n¹³ log n) = O(n¹³λ) bits. Since log N = Θ(n¹⁴), the bound is O((log N)^{13/14} log log N).
- L119, rounding: the least n with q^D ≥ N gives log N ≥ (n−1)¹⁴ ln 2, so the regime holds as N → ∞. The construction is existential but valid for an upper bound. I found no hidden blow-up in the colour count.
- (c) Taken on its own terms, 13/14 is below the cited 997/1000, so the improvement is genuine if that baseline is quoted correctly. I did not check the external baseline.
- L123–127, the Chevalley–Warning remark: 2r equations of total degree 4r < d, and the third difference of the Shi–Dong cubic is 6N(w). Correct, and not load-bearing.

**finite.md: Erdős #160 finite bounds**
- L29: the word has 98 symbols over 8 colours, and 946 + 606 = 1552 = Σ_{d=1}^{32}(98−3d), so the counts are consistent.
- The word equals SEED with 71: 4→1, 80: 1→4, 89: 2→6, 90: 4→2, plus an appended 4. By hand I checked every 4-term progression containing 71, 80, 89, 90 or 98, about 300 of them, and all have at least 3 colours. Every other progression in [98] is unchanged from Schluer's 97-word, so h(98) ≤ 8 reduces to that input.
- L36: the `extensions()` branch-and-bound looks complete. It branches on the first site changed and keeps earlier sites at their original values. The disjoint-row lower bound is 3−j per row. It raises an error if a repair is found with budget left, which certifies minimality at 4. I did not rerun it to confirm the "exactly 2 repairs" count.
- L74: the lifting lemma is correct. When d ≢ 0 (mod p), the modular rule sees a nonzero-step progression mod p, which covers wraparound. When d ≡ 0, the quotients form a nonconstant progression. Also 213·102 = 21726, and p(p−1) = 472,040,802.
- L76–81: I checked all 12 steps 4⁶c¹³ ≤ 3¹³u⁶ by logs. The endpoints are 3p for the seven modular rows and 35·3217 for the last. The 3-colour word `001210210122` passes all 4-term progressions in [12] by hand. Also 102¹³ > 21727⁶ and 102⁴¹ < 21727¹⁹, and the induction uses M−1 ≤ (N−1)/p. Minor: at L81, M ≥ 6 actually holds, not just 5.
- L49–60: the Fourier cutoff m² − p ≤ (p−m)^{3/2} and the (k+1)⁴ bound are correct. The collision starts (j−i)/(u−1) − i match `distinct_starts`. The zero-merge condition is correct (−1 ∉ H because m is odd).

**weighted.md: Erdős #107**
- L127–143: at s = 6, T(1..6) = 1, 6, 16, 26, 31, 32. F matches the classical bounds at sums 7 and 8, the smallest F at sum 9 is F(3,6) = 16, and all other pairs have F ≥ 25. So the 33-point and block-size-25 statement follows, with Baek's theorem cited for the (3,6) case.
- L28–51: I checked these arithmetic points: K+6 < u/48 at u = 2048, 12 + 20·17/15 < 35, the formula for z_j, and the 19/10 and 4 bounds.
- finite.md table: the counts chain consistently across rows (840, 5664 and 15532 recur). H₃ has 37 points, and a positive-determinant basis change preserves orientation.

**Not verified**
- I had no shell tool in this session, so I did not run `verify.py`, `oracle.py`, `lattices.py`, `circle.py` or `weighted.py`. That includes the byte-for-byte certificate, the 21727 rule, the lattice enumerations and the 111,115-node search. The `python3 -I -B verify.py` replay from the README is the outstanding step before merge.
- External inputs taken on trust: Schluer's 97-word, Baek's theorem, Schroeder's theorem, and the 997/1000 baseline.
- Optional wording fixes, none blocking: L105 (bits versus value), L96 (spell out ⌊G⌋ ≥ 2c), L59 (state gcd(q,6) = 1 explicitly).
