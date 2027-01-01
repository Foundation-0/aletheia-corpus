# Wasan bare operators — Seki elimination, Seki–Bernoulli, Takebe *zōyaku* / *tetsujutsu*, Ajima slice, Wada branch

Phase-1 notes only. Script: `t0_raw/wasan_enri_lab.py` (stdlib `Fraction` + `decimal`, seed 498).
Historical anchor for the shuffle table: Naoki Osada, *Determinants by Seki Takakazu from the group-theoretic viewpoint*, ASPM 79 (2018), 83–99. The cycles below are Osada’s reading of *Kaifukudai no hō* (1683). Re-derived here; not copied as a numerical claim from that paper’s prose.

RAG (read-only `epistemic_rag.sqlite`): `op:madhava_rational_remainder` already indexes the Kerala O(1/n^7) tail; `tradition:T3_south_asian_prosody_grammar_kerala`; `lpi:LPI-493`; `portal:P023` (Padé–Borel). Plain fraction-free elimination / CRT are treated as already indexed. Nothing below is a new determinant algorithm.

## Operator A — dihedral expansion of det (*kōshiki* × *shajō*)

Let σ = (1 2 … n), τ(1)=1 and τ reverse {2,…,n}. D_n = ⟨σ, τ⟩, |D_n|=2n.
Oblique products of a shuffle ρ are the 2n monomials

    Π_j x_{ρ(τ^t σ^s (j)), j}    t∈{0,1}, s∈{0,…,n-1}.

Osada Prop. 1 sign, multiplied by sgn(ρ), is the Leibniz sign iff {ρ_k} is a left transversal of D_n:

| n mod 4 | extra sign on (s,t) | why |
|---|---|---|
| 0 | (−1)^{s+t} | |
| 1 | +1 | τ even, so the anti-diagonal family does not flip |
| 2 | (−1)^s | |
| 3 | (−1)^t | τ odd; this is the manuscript’s “odd order: left creative, right annihilative” |

Checked: greedy transversal + this sign equals Leibniz det on 30/30 random integer matrices for n=3,4,5 and 5/5 for n=6.

### The 1683 n=5 table is two bugs, not one

Seki’s 12 shuffles (Osada §6.2), all even:

    id, (2 3)(4 5), (2 4)(3 5), (2 5)(3 4),
    (3 4 5), (2 4 3), (2 5 4), (2 3 5),
    (3 5 4), (2 5 3), (2 3 4), (2 4 5).

Facts from the script:

- sgn(σ_5)=+1, sgn(τ_5)=+1, so D_5 ≤ A_5. A transversal of the 12 left cosets must contain odd permutations. The 1683 list has parities [+1]×12.
- Exactly 6 distinct left cosets. The identifications ρ∘τ = another listed shuffle are
  ρ0∘τ=ρ3, ρ1∘τ=ρ2, ρ4∘τ=ρ7, ρ5∘τ=ρ6, ρ8∘τ=ρ11, ρ9∘τ=ρ10,
  i.e. Osada’s ρ1τ=ρ4, ρ2τ=ρ3, ρ5τ=ρ8, ρ6τ=ρ7, ρ9τ=ρ12, ρ10τ=ρ11.
- Bug 1, *kōshiki*: even double cover of 6 cosets, odd cosets absent.
- Bug 2, *shajō*: the manuscript’s uniform odd-order rule is the n≡3 (mod 4) character (−1)^t. For n=5, τ is even, so Prop. 1 puts the same sign on left and right obliques. A correct transversal with the verbal (−1)^t sign still mismatches det on 28/30 matrices.

Integer witnesses (seed 498):

- M = [[-1,-2,2,-2,-1],[1,2,-2,1,-1],[1,-1,0,-2,2],[0,0,2,1,2],[-1,2,-2,1,0]]
  det = −42, 1683-list + Prop. 1 sign = −12, 1683-list + verbal (−1)^t = 0.
- Repeated-row matrix (det = 0):
  S = [[1,-1,-1,-2,2],[1,-1,-1,-2,2],[-1,-2,-1,0,1],[-1,2,1,-1,-2],[-2,0,-2,-2,2]]
  1683-list + Prop. 1 = 8 (declares a singular matrix nonsingular). 30/30 repeated-row samples did this.
  Verbal sign returned 0 on those 30, and also returned 0 on the det=−42 matrix (false common root).

n≤4: D_n is not inside A_n (sgn(τ_3)=−1, sgn(τ_4)=−1) and the 1683 shuffles for n=4 are a real transversal. Prop. 1 matches det 30/30. Elimination problems whose Sylvester/Bézout matrix has order ≤4 sit inside the verified cone. Order 5 does not, until the leaders are replaced by a true transversal and the sign follows n mod 4.

*Jun* / *gyaku* (forward/backward) are the rearrangement steps that build the next shuffle (Osada: attach 1, conjugate by the previous block). They are not the ± of the monomial. Reading them as signs is the old mis-decoding.

This expansion is still n! arithmetic. It is not a competitor to fraction-free elimination. The typed content is the coset decomposition and the place it breaks.

## Operator B — resultant vanishing vs real root type

Accept the field-blindness of the vanishing predicate.

Minimal witness, independent of the cubic Hermite minors:

- f_C = (x^2+1)^2. gcd(f_C, f_C') = x^2+1, discriminant −4. No real root. Res(f,f')=0.
- f_R = x^2(x−1)^2. gcd = x^2−x, discriminant +1. Two distinct real (double) roots. Res(f,f')=0.

Seki’s eliminant sees the common factor over the algebraic closure in both cases. The real invariant is the discriminant of the square-free kernel (or the signature of the Hermite form on that kernel). A correct n=5 determinant does not add that invariant. Order-5 *shajō* repair and the R-vs-C barrier are different repairs.

## Operator C — *ruisai shōsa* (Seki–Bernoulli, B_1 = +1/2)

Recurrence used by the 1712 table, solved forward:

    Σ_{j=0}^{m} C(m+1, j) B_j = m+1,    B_0 = 1.

This forces B_1 = +1/2, not the modern B_1 = −1/2. Even-indexed values then agree with the modern list. Computed B_0…B_12:

    1, 1/2, 1/6, 0, −1/30, 0, 1/42, 0, −1/30, 0, 5/66, 0, −691/2730.

The published Katsuyō row is the prefix through B_10 = 5/66 (odd indices after B_1 zero). B_12 = −691/2730 is the same recurrence one step past that row, not a claim about the woodblock.

Power sum, this convention:

    Σ_{k=1}^{n} k^p = 1/(p+1) Σ_{j=0}^{p} C(p+1, j) B_j n^{p+1−j}.

Matches the direct sum for p=1..8, n=0..14.

Ibn al-Haytham’s closed form

    Σ k^4 = n(n+1)(2n+1)(3n^2+3n−1)/30

equals that polynomial on n=0..29. It is one polynomial. It does not generate B_j for every p.

Zhu Shijie *zhāochā* on the single table S_4(0),…,S_4(7): Newton coefficients

    Δ^k S_4(0) = 0, 1, 15, 50, 60, 24, 0, 0

and the monomials

    0, −1/30, 0, 1/3, 1/2, 1/5

equal the Seki polynomial. So one 招差 table is the Newton series of one power sum. *Ruisai* is the further fact that those monomials are coordinates of one p-independent sequence B_j.

Jyeṣṭhadeva’s arc-increment argument produces the Taylor ratios of sin, a different rational function of the index. It was not re-derived numerically in this script. The tested ratio for Operator E is not a Bernoulli number.

## Operator D — *zōyaku-jutsu* = dyadic Richardson with ratio 4^m

    r_{k,m+1} = (4^m r_{k,m} − r_{k−1,m}) / (4^m − 1),

m = 1,2,… on a sequence whose step halves. Equivalent algebra: first column removes the h^2 term with the factor (4·fine − coarse)/3.

Circle of diameter 1, radical tower from the square (decimal prec 90, Machin oracle π = 16 arctan(1/5) − 4 arctan(1/239)):

- inscribed p_n = n sin(π/n), circumscribed q_n = n tan(π/n), n = 4,8,…,1024.
- Raw n=1024: p−π = −4.928313×10^{−6} (4 matching decimals), q−π = +9.856667×10^{−6}.
- Inner corner after 8 eliminations: p−π = −7.057701×10^{−41}.
- Outer corner: q−π = +2.987530×10^{−27}. Same depth, outer residual ~10^{14} times the inner residual. The tiny error is the inscribed corner.

Signed outer column at n=1024, minus π:

    col0 +9.86e-6
    col1 −1.48e-10
    col2 +9.05e-15
    col3 −2.21e-18
    col4 +2.16e-21
    col5 −8.47e-24
    col6 +1.34e-25
    col7 −8.96e-27
    col8 +2.99e-27

Odd columns of the circumscribed tableau are below π. They are not upper bounds. Even columns stay above. Every inner column at n=1024 stayed below π (one-sided). A two-sided enclosure built by accelerating both polygons is false at every odd column. Checked from n=8 upward; the first crossing is already (n=8, column 1).

Same inner sequence, last index:

- one Aitken step = Wynn ε_2, error +3.711×10^{−11} (9 digits).
- Wynn ε_4, error −2.129×10^{−15} (14 digits).
- full ratio-4 corner, error −7.06×10^{−41}.

ε_2 is Aitken. The ratio-4 tableau is the sum of the known spectrum {4^{−1}, 4^{−2}, …} coming from the even Taylor powers of sinc. ε discovers that spectrum one ratio at a time.

### Where the same algebra is exact in Q

Trapezoid on [0,1], exact `Fraction`, then the same ratio-4 map.

- ∫_0^1 x^6 dx = 1/7. Degree 6, so the Euler–Maclaurin error is a finite sum of h^2, h^4, h^6. At N=16 the entry after three eliminations is the integer 0.
- Steinmetz slice, transported to [0,1] as ∫ (32u−32u^2) du = 16/3 (volume of two unit cylinders). Quadratic. N=4 column 1 is already 0, and later columns stay 0. One *kugiri* acceleration terminates.

So on a polynomial jet of degree ≤ 2m, m steps of *zōyaku* are exact rational arithmetic. That is the only place the operator can be dropped into an interval enclosure without an extra remainder majorant.

### Where it stalls, and the exponent you can read off

Trapezoid of ∫_0^1 √(1−x^2) dx = π/4. Deepest 4^m entry:

    N=64:  1.899×10^{−4}
    N=128: 6.701×10^{−5}

Raw error ratio err(N)/err(2N) → 2.8278 at N=64→128. Pure h^2 would give 4. The limit 2^{3/2} = 2.828… is the h^{3/2} endpoint contribution. Agrees with the stall neon reported at N=64 (~1.90×10^{−4}).

Midpoint on ∫_0^1 x^{−1/3} dx = 3/2. Raw ratio → 1.5872 = 2^{2/3}. Deepest 4^m entry at N=128 is still 7.60×10^{−3}. After x = t^3 the integrand becomes 3t, and the trapezoid equals 3/2 at N=1.

Binomial series of the singular integrand is not the repair. Termwise integration of (1−x^2)^{1/2} = Σ C(1/2, k)(−1)^k x^{2k} on the closed interval [0,1]:

    K=5 err 9.67×10^{−3}; K=20 err 1.09×10^{−3}; K=80 err 1.33×10^{−4}.

Doubling K multiplies the error by about 1/2.8, the same h^{3/2} class. The series moves the branch point onto the endpoint of the summation. The repair that changes the class is the substitution (x=sin θ for the semicircle area; x=t^3 for the cube-root / A_2 chart), after which the trapezoid spectrum is the even one, or exact.

Consequence for a certified defect integral: run ratio-4 only on a polynomial (or analytic) amplitude whose (2m)-th derivative is bounded, and let a Markov bound on that derivative pay for the tail. On a weight whose derivative is unbounded in the original coordinate, change variables or change the Jacobi weight first. Ratio-4 applied directly to the singular chart does not tighten a rigorous bracket; odd columns can leave the true value, as the circumscribed polygon already shows.

## Operator E — alternating tail vs ratio 4

Leibniz partial sums of π/4 at n, 2n, … . Corner error of the tableau:

| n | raw | ratio 4^m (circle filter) | ratio 2^m (1/n tail) | Madhava R_3 = (n^2+1)/(4n^3+5n) |
|---|---|---|---|---|
| 8 | 3.11×10^{−2} | 3.11×10^{−2} | 3.11×10^{−2} | 5.91×10^{−8} |
| 32 | 7.81×10^{−3} | 4.86×10^{−3} | 1.46×10^{−5} | 4.06×10^{−12} |
| 128 | 1.95×10^{−3} | 1.19×10^{−3} | 2.07×10^{−9} | 2.50×10^{−16} |

The circle filter barely moves. The dyadic filter matched to a 1/n tail reaches 10^{−9}. The Kerala rational end-correction, already the RAG operator `op:madhava_rational_remainder`, reaches 10^{−16} at the same n. These are three different filters. *Zōyaku* is the even-power, monotone, known-ratio filter. *Antyasaṁskāra* is a rational model of an alternating tail. Feeding one series to the other filter is a type error.

## Operator F — *tetsujutsu* ratio, corrected series

The series in the brief,

    (arcsin √x)^2 = x Σ_n (2n)!!^2 / (2n+2)! · (4x)^n,

disagrees with the Cauchy square of the standard arcsin series. The factor is exactly 2^{2n−1}.
Verified closed form (n=0..13, exact `Fraction`):

    (arcsin √x)^2 = x Σ_{n≥0} a_n x^n,
    a_n = 2^{2n+1} (n!)^2 / (2n+2)!
        = 2^{2(n+1)−1} / ((n+1)^2 C(2n+2, n+1)).

Equivalently the ordinary generating function

    (arcsin √x)^2 = Σ_{n≥1} 2^{2n−1} x^n / (n^2 C(2n, n)).

Step ratio, exact for n=1..13:

    a_n / a_{n−1} = 2 n^2 / ((2n+1)(n+1)).

That is the single rational function behind the even/odd split printed in *Tetsujutsu sankei* (the split only clears a factor 2 in the denominator). The bare operator is: reconstruct this ratio from the coefficient list.

Rank test, exact Gaussian elimination over Q. Model

    (Σ_{j=0}^{d} p_j n^j) a_n − (Σ_{j=0}^{d} q_j n^j) a_{n+1} = 0.

- Arcsin-square coefficients, d=2, 8×6 matrix, rank 5. One-dimensional kernel. The ratio is recovered.
- Somos-4, a_1…a_18 = [1,1,1,1,2,3,7,23,59,314,1529,8209,83313,620297,7869898,126742987,1687054711,47301104551], Ptolemy identity a_m a_{m−4} = a_{m−1}a_{m−3}+a_{m−2}^2 holds in Z. d=2 rank 6/6. d=3 rank 8/8. No rational step-ratio of degree ≤3.
- Ferromagnetic K_4 Lee–Yang at u=1/2: coefficients [1, 1/2, 3/8, 1/2, 1], a length-5 palindrome. An order-1 ratio model on four steps is interpolation. The constraint actually in use is the palindrome P(z)=z^{deg}P(1/z), already consumed by the Möbius shift. *Tetsujutsu* does not add a relation on Pal_n^G or on Somos-4.

## What was not tested

Matsunaga’s 1715 shuffle list was not transcribed; only a greedy transversal plus Prop. 1. Ajima’s Malfatti eliminant was not built, so its matrix order is open. Wada’s manuscript tables were not line-checked; the binomial-on-[0,1] probe is the operator that was actually run. No Lean, no packaging.
