# Referee report: claimed bound C₉₀ₐ ≤ 13081 (`teorth_c90a/`, commit d006272)

**Bottom line:** I found no critical gap. All four mathematical claims hold up when checked by hand, and the rounding directions are correct. The one real weakness is that the whole tail credit depends on an unchecked match between Sonny's printed `L_tail_hi` and the cubic majorant in the proof (minor fix 1).

**What this audit covers.** I only read the files; no edits. I had no shell, so I did not run `check.py`, `oracle.py` or `controls.py`. The following numbers are **not** independently confirmed:
- the tail multiplier ρ < 0.218637 and the oracle's 0.216766;
- the extra divisor credit E;
- the stage costs ΣJₙ;
- the count of 3,745,563 smooth integers.

I checked the formulas, the integer encodings and the rounding directions in the code against PROOF.md. I did not look at `lower/` (it is about modulus 48, not this bound).

## 1. Cubic change of measure and the tail multiplier — sound
- **Peak of φ.** φ(t) = 27(t−1)₊/(4t³) is largest at t = 3/2, where it equals 1. So charging 1 to each "some D_q ≥ 3" outcome is valid.
- **Doubling sum.** Terms with 2ʲz < 1 vanish. Starting from the first t = 2ʲz in [1,2): Σₖ 27(2ᵏt−1)/(4·8ᵏt³) = (27/4t³)(4t/3 − 8/7) = 9/t² − 54/(7t³).
  - Its derivative vanishes at t = 9/7, which lies in [1,2), giving 49/9 − 98/27 = **49/27**. Correct.
- **Tilted laws.**
  - E D³ = 1 + c(7q²−2q+1)/(q−1)³ follows from the tail sums; u_q and v_q are correct.
  - `tilt.py:15-17` encodes them exactly: z/t = u and o/t = v, over the common denominator p²·((b−a)(p−1)³ + b(7p²−2p+1)).
- **Independence.** W depends only on the coordinates for primes ≤ 31, and the comparison law is a product. So weighting by W·Y³ tilts each D_q for 1000 < q ≤ 10⁷ by D_q³ separately, and they stay independent.
  - Once the other coordinates are fixed, Y/x = z·2ʲ with z fixed whenever every block variable is 1 or 2.
  - b_j ≤ (Πu)·e_j(v/u) ≤ (Πu)·Sʲ/j! (Maclaurin), and the maximum over j is at j = ⌊S⌋. Nothing is hidden here.
- **Rounding in `tilt.py`.** The odds sum and the "bad" union bound are rounded up (`:20-21`). The product Πu is rounded up step by step (`:22`). The index is i = ⌊S′⌋ with S′ ≥ S, so Sʲ/j! ≤ S′ʲ/j! ≤ S′^⌊S′⌋/⌊S′⌋!. This is a rigorous upper bound.
- **Oracle check.** `tilt_oracle.py` truncates to the first 32 atoms with lower bounds ℓ_j and charges all unrepresented mass at 1. Since φ ≤ 1, the bound 49/27·max ℓ + missing is valid. It also asserts the block size is 664579 − 168.
- **Tail formulas.** The parent majorant 4cM/(27δ²·225·(30−7.001c)N²) and the quadratic bound c/(4δ·225·N·(1−α₂)) both follow from p_j − 1 > 15j and Π(1+α/k) ≤ (j/N)^α. The integral comparison is valid because α < i.
  - The Dusart step and the inequalities e^(519/200) < 6703/500 and e^(6703/500) < N are asserted exactly (`check.py:30-36`).
- **Direction of the subtraction.** `check.py:54` subtracts (1−ρ)·`L_tail_hi`, and `L_tail_hi` is the same term that sits inside u. This is correct provided `L_tail_hi` is at least the cubic majorant — see minor fix 1.

## 2. The 18 new moduli 13082–13099 — sound
- **Factorisations, checked by hand:**

| n | factorisation | largest prime |
|---|---|---|
| 13082 | 2·31·211 | 211 |
| 13083 | 3·7²·89 | 89 |
| 13084 | 2²·3271 | 3271 |
| 13085 | 5·2617 | 2617 |
| 13086 | 2·3²·727 | 727 |
| 13087 | 23·569 | 569 |
| 13088 | 2⁵·409 | 409 |
| 13089 | 3·4363 | 4363 |
| 13090 | 2·5·7·11·17 | 17 (31-smooth) |
| 13091 | 13·19·53 | 53 |
| 13092 | 2²·3·1091 | 1091 |
| 13093 | prime | 13093 |
| 13094 | 2·6547 | 6547 |
| 13095 | 3³·5·97 | 97 |
| 13096 | 2³·1637 | 1637 |
| 13097 | 7·1871 | 1871 |
| 13098 | 2·3·37·59 | 59 |
| 13099 | prime | 13099 |

  - Only 13090 is 31-smooth.
  - The other 17 have distinct largest primes, all ≥ 53, each to the first power.
  - 13098 is the only case where m has a prime ≥ 37 (namely 37). The c₃₇ factor and the "ordinary geometric after conditioning" step (Pr(T ≥ e+j | T ≥ e) = r⁻ʲ) are both handled (`perturb.py:99-102,63-66`).
- **Divisor interactions.** Each modulus in the range belongs only to the stage of its largest prime, with d = m and exponent 1. Every proper divisor d of m has dp ≤ n/2 < K, so `a_p⁺ ≤ h/(p−1) − (τ(m)−1)/p`.
  - If h < H_p, the whole step from a_p to a_p⁺ stays below δ_p, so the slope bound c_p·min(1, c_p·B) applies. Both branch bounds check out.
- **Second moment.**
  - E D² = 1 + c(3q−1)/(q−1)².
  - Σ_{d≥2} (p−1)d²/pᵈ = b_p + 1/p, checked algebraically.
  - (s−δ)₊ ≤ s²/4δ.
  - The enlarged inputs still satisfy a_q ≤ τ(R_<q)/(q−1).
  - The U recursion in `perturb.py:44-46` and `perturb_oracle.py:61-62` matches PROOF.md:213 and rounds up.
- **Savings.** All probability masses are floored and truncated mass is dropped. Each integrand is non-negative, so the saving is a valid lower bound.
- **Cost of 13090.** Charging 1/13090 is valid: its conditional mass is at most (1/13090)/P_P with P_P ≥ Q.
- **The 0.000335173962 figure is not machine-asserted** — see minor fix 2.

## 3. Pairing of 31-smooth divisors on (10¹⁰, 10¹³] — sound
- **Pairing bound.** Every counted divisor is at most 354 < √n. So #{d | n : d·pʲ < K} ≤ τ/2 for j = 1, 2. Since (p+1)/p² ≤ 1/(p−1), this gives C_p ≤ τ/(2(p−1)).
- **Minimum.** If τ ≥ 2δ(p−1) and h ≥ τ, then (h/(p−1) − δ)₊ ≥ τ/(2(p−1)) ≥ C_p. The minimum equals C_p, and the identity (y−C)₊ = y₊ − min(C, y₊) holds.
- **Weights and stages.** The weight Π(1−1/q)·W(supp n)/n is the correct weighted law. j = 3 never occurs because K < 37³. There are exactly 130 primes between 37 and 818.
- **Enumeration.**
  - `smooth.py:105-127` generates each n once, adding primes in decreasing order.
  - The divisor list contains exactly the divisors of n that are ≤ 354.
  - Every value is floored (`:67,92,110`).
  - The threshold ⌈2δ(p−1)⌉ is the right integer form of the condition.
  - `smooth_oracle.py` recomputes the credit exactly and asserts the count of 3,745,563.
- **No double counting.** E only covers primes ≤ 818 and only strengthens the bound on the original value V*. The tail covers primes > 10⁷. The costs J bound V⁺ − V* separately. So no saving is counted twice. This is true even at p = 53, 59, 89, 97, 211, 409, 569 and 727, where E and the new moduli share a prime: E only tightens the bound on V*. The one remaining dependency is that Sonny's G contributes zero for n > 10¹⁰ (minor fix 4).

## 4. Final sum and match between code and proof — sound
- **Parent sum.** I0 + L_fin + L_mid + L_tail − G − Λ − R = 0.99988517126291, matching `U_tot_hi` (`mpfr.txt:20`). This is below 0.999885171263, so the parent bound is rounded up.
- **Combined total.** 0.781 × 0.000173715890 = 0.00013567211009. Then 0.999885171263 − 0.00013567211009 − 0.000088465440 + 0.000335173962 = **0.99999620767491 < 1**, a margin of about 3.79e-6.
- **Rounding directions:**
  - the parent sum uses an upper bound;
  - the subtracted tail term uses 0.000173715890 < `L_tail_hi`, so less is subtracted than allowed;
  - E is a lower bound;
  - the cost is an upper bound.
- **Exact arithmetic.** All core arithmetic uses integers or `Fraction`; decimal literals go through `F('…')`, which is exact. No floats appear in `check`, `tilt`, `perturb`, `smooth` or the oracle files.
- **Two independent routes.** `check.py` builds on the MPFR log and `oracle.py` on the Arb log. They share no code, and both pin their input hashes.

VERDICT_C90A: PASS_WITH_MINOR_FIX
CRITICAL_GAPS_COUNT: 0
MINOR_FIXES_COUNT: 5

1. **`L_tail_hi` is never checked against the cubic majorant** (PROOF.md:124, PROOF.md:216; check.py:47; oracle.py:19-20). The 0.219 multiplier is valid only if Sonny's `L_tail_hi` is at least 4cM/(27δ²·225(30−7.001c)N²), where M = Ẽ[(Π_{q≤10⁷} D_q)³]. Neither checker recomputes M or asserts this. The credit it unlocks (0.781 × `L_tail_hi` ≈ 1.36e-4) is about 36 times the margin. Add an exact computation of M and the assert, or cite the exact line in `verify_mpfr.c`.
2. **The checkers assert looser bounds than the proof states** (check.py:53, check.py:55; oracle.py:33; perturb_oracle.py:124; smooth_oracle.py:148). They test `charge < 0.0003355`, `total < 0.999997`, `extra > 0.000088465`, `< 0.000336` and `> 0.000088`. PROOF.md:88, PROOF.md:230-231 and PROOF.md:240 state 0.000088465440, 0.000335173962 and 0.99999620767491. The conclusion "< 1" is still rigorous, but the stated decimals are not machine-certified. Tighten the asserts to the stated values.
3. **The comparison argument for the new moduli is compressed** (PROOF.md:135-143). The claim that the maximum of the branches is directionally convex only holds for increments of future inputs, which raise both V₁ and B. Each branch also needs to be written as (1−ρ/p)V₁ + ρΣw_dV_d with ρ ≤ p, so that it is a positive combination. State these conditions explicitly as a lemma.
4. **E's non-overlap with Sonny's G is only cited by URL** (PROOF.md:79, PROOF.md:90). Say explicitly that Sonny's term contributes exactly zero for n > N_lim at the 130 primes, rather than bounding it. Also say that `G_p_hi_lo` (mpfr.txt:7) covers only p > K/16.
5. **`tilt.py` does not assert the block size** (tilt.py:10-12). It filters to p > 1000 but, unlike tilt_oracle.py:56, never checks that the block has 664579 − 168 primes. Add the assertion so the two implementations check the same thing.
