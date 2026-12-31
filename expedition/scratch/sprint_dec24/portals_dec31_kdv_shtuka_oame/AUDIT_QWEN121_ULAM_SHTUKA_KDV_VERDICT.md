VERDICT: CONFIRMED_SOUND | P0: 0 | P1: 0 | P2: 3

# Blinded Independent Referee Report — Cross-Examination of Review A, Manuscripts U and C, and the Finite Verifier

**Method and scope.** Read-only audit. All four files were read in bounded slices (report in ≤85-line slices due to long lines; verifier in two slices of ≤450 lines; manuscripts at the exact cited ranges, cross-pinned with `grep`). I independently re-derived every load-bearing computation by hand. **I did not execute `verify_review_a.py`** (no shell in this session); my confirmation of the finite claims rests on independent re-derivation of the critical paths plus line-by-line code reading, not on a re-run. The reported check count (577,796 = 2 + 71,407 + 7,802 + 490,468 + 8,117) is arithmetically consistent and the per-suite magnitudes match my recount of the loop ranges, but the exact totals and the stdout SHA-256 are not re-certified here.

**Bottom line.** Review A's three new finite theorems are correct as stated, with all quantifiers and boundary cases intact; I found no counterexample and no gap in any of the three proofs. Every refutation of U and C that I was asked to check is mathematically accurate, fairly scoped, and correctly cited against the raw text (one ±1-line citation nit). The manuscripts' errors are real but localized, exactly as Review A describes. Three minor packaging/coverage items are logged as P2.

---

## Part 1 · Cross-check of Review A's refutations of U (`manuscript_u_spec_z.txt`)

### 1.1 §10, L2013–2118 — CONFIRMED, fair
- **Omitted block clause (L2013–2018).** Raw text at L2016–2018: Gaussianity requires "a further condition of decomposition into blocks along the digits, **which we do not transcribe**." Review A's "omitted block clause" is textually exact. The remark "covariance does not establish Gaussianity or joint independence" is correct and is not a misreading: U itself separates the digit-calculus covariance (condition (b)) from the Gaussian upgrade; Review A flags the missing clause, not a contradiction.
- **Def. 10.2 (L2041–2056), Thm. 10.3 (L2058–2076).** Line numbers pinned by grep: Def. 10.2 at L2041, Thm. 10.3 at L2058. The "expression grammar, complexity cutoff" are indeed absent ("an expression of bounded complexity" is unquantified in the transcription).
- **Logical overreach (L2072–2075, L2145–2147, L2854–2857).** Confirmed verbatim: L2072–2073 "the object is a model of the dimension theory of the spaces Wp,N, **exact to within 1/k**"; L2144–2146 "computes the dimensions of the classical spaces of auxiliary polynomials"; L2854–2857 the same gloss in Figure 3. The two implications of Def. 10.2 (zero-estimate ⇒ len ≤ 1/k; auxiliary witness ⇒ len ≥ 1) constrain `len` only on pairs satisfying the respective hypotheses; they do **not** yield a uniform bound |Θ·rel − normalized classical dimension| ≤ 1/k on arbitrary pairs. The charge is logically sound and correctly aimed at the *interpretive gloss*, not at the reported Lean theorem — Review A explicitly says "Upper/lower decision rules are enough for some contradictions." Fair.

### 1.2 §12, L2512–2515, split prime 3 in Q(√−5) — CONFIRMED, airtight
Raw text at L2512–2514: "the two scales x and qx differ by a prime at which every Frobenius is trivial, so that **multiplication by an element of norm q**, whose local index the norm formula computes, relates the two scales…". Independent verification:
- In O = Z[√−5] (disc −20), X²+5 ≡ X²−1 (mod 3) has distinct roots ±1 and 3 ∤ 20, so (3) = 𝔭𝔭̄ splits completely; the extension is Galois, so "completely split" applies.
- No element of norm 3: a²+5b² = 3 forces b = 0, a² = 3, impossible. The primes above 3 are non-principal (class number 2).
- Even a *rational* norm 3 is impossible: a²+5b² = 3c² mod 5 gives a² ≡ 3c²; 3 ∉ {0,1,4} = squares mod 5, so 5|a and 5|c; then mod 25, 5b² ≡ 0, so 5|b. No primitive solution. The verifier's exhaustive mod-25 "descent" check is a valid certificate of exactly this.
- Review A's scoping — "This refutes the suggested mechanism, not the estimate" — is fair: U disclaims having followed the proof of (ii), and the fix (use ideals, or prove principality) is correctly stated. The heuristic as written is false for general Galois L/Q.

### 1.3 Def. 13.3, L2655–2685 — CONFIRMED, airtight
Raw text: the datum requires entire Λ_k, no zeros in Re s > ½, polynomial growth in Re s ≥ 0, bounded below on Re s = 2, and then asserts "a logarithmic datum is obtained from Brauer's theorem with the Λ_k **completed Hecke L-functions**." Independent check against the completed Riemann function π^{-s/2}Γ(s/2)ζ(s):
- **Poles:** at s = 0, 1 before regularization — not entire.
- **Growth:** at s = 2n, π^{-n}(n−1)! beats every polynomial (the verifier's exact "gamma recursion" Γ(i+1)/4^{i+1} = (i/4)·Γ(i)/4^i with π < 4 is a legitimate integer certificate of this).
- **Decay on Re s = 2:** |Γ(1+it/2)| ~ √(π|t|)·e^{-π|t|/4} (Stirling) while |ζ(2+it)| ≤ ζ(2); the product tends to 0, so "bounded below on Re s = 2" fails. Polynomial regularization cannot repair exponential decay or factorial growth.
- **Zero-freeness** right of ½ is GRH-strength input, not supplied by Brauer induction.
Review A correctly notes Thm. 13.4 takes the datum as a *hypothesis* (no circularity claimed) and that a different regularization such as (s−1)ζ(s) changes the logarithmic-derivative bookkeeping. "Faulty proposed input" is the right classification.

### 1.4 §16, L3378–3471 — CONFIRMED, all three counterexamples valid
Pinned by grep: the functor passage is exactly L3378–3388; Def. 16.4 at L3460; the implication "such a datum gives a finite linear structure of mass 1" at L3465. I read Prop. 16.2 (L3348–3371) to check the hypotheses actually invoked.
- **False functor identification.** U writes "sp is j∗, red is i∗j∗, the functor which glues the two strata." On the trait S = Spec O, (j_*K)_s = K, so i^*j_*K = K ⊗_O O/π = K/πK = **0** (π invertible in K) — this is in fact a standard recollement identity. The closure-then-reduce assignment gives O/πO ≠ 0 for the closure of the generic line inside O. The identification is false as written; Review A's cokernel-vs-Tor remark is also correct. Airtight.
- **Def. 16.4 D4 counterexample.** C = (f.g. abelian groups) × (finite-dim Q-spaces), W = (Z, Q), ℓ_p = F_p-dimension in the first factor. I verified every hypothesis against Prop. 16.2(c): X^sat = (sat X₁, X₂) since Q^ι/X₂ is torsion-free; X^sat/X = (finite torsion, 0), so ℓ(X^sat/X) < ∞; ranks ℓ_p(S/pS) = rank S₁ are p-independent; ℓ_p(W/pW) = 1. The nonzero saturated subobject (0, Q) has torsion-free quotient (Z, 0) and rank 0, violating D4. Valid, and it persists for every faithful special-fiber length. Airtight.
- **D5 counterexample.** Eventually-constant sequences, W = constant Z, ℓ_p = Σ 2^{-i} dim_{F_p} X_i. All Prop. 16.2 hypotheses hold (componentwise saturation is eventually constant; ℓ(X^sat/X) finite). Saturated subobjects of W are finite/cofinite position sets. The chain of first n even positions has mass → Σ_{k≥1} 4^{-k} = 1/3 (the verifier's exact geometric-sum check), but every available upper bound is cofinite, contains an odd position j, and leaves residual mass ≥ 2^{-j} > 0. No completing bound with remaining length → 0 exists. D5 fails. Airtight.

**Fairness verdict for U:** no misread hypothesis found. Review A consistently distinguishes reported Lean theorems (not disputed) from manuscript glosses and proposed inputs (disputed), and its §10/§12/§13/§16 charges attach to the correct textual objects.

---

## Part 2 · Cross-check of Review A's refutations of C (`manuscript_c_moving_legs.txt`)

### 2.1 Prop. 2.7, L406–418 — CONFIRMED; the doubled-origin counterexample is valid
Raw statement (L406–418): M every element an n-th power; X integral, D prime divisor with X normal at its generic point; dominant ρ_t with ord_D(ρ_t^*f) = ord_D(f); bundle E with cocycle isomorphisms Φ_t off D; conclusion ord_D det Φ_t = 0. The proof's first sentence: "The hypothesis implies that each ρ_t fixes the generic point η of D."

Independent reconstruction of Review A's counterexample:
- X = affine line with doubled origin D, D′: integral, locally smooth (so O_{X,D} = k[x]_{(x)} is a DVR — normality at η holds), **nonseparated**.
- ρ₁ = id; for t > 1, ρ_t collapses chart U onto chart U′ via the coordinate. Well-defined on the overlap, dominant, idempotent, ρ_{st} = ρ_sρ_t, induces the identity on K(X), hence preserves ord_D trivially; maps X∖D into itself. M = R≥1 satisfies the n-th-power hypothesis.
- E = O(D): frame x^{-1} on U, frame 1 on U′; a line bundle. E|_{X∖D} is trivial with global frame 1 (on U∖{0}, 1 = x·x^{-1} with x a unit there); ρ_t^*E ≅ O_X for t > 1. Φ_t = rational identity is a genuine isomorphism off D; the cocycle holds since all maps are the identity on K(X).
- **At D:** source frame 1, target frame x^{-1}; the identity has coefficient x, so ord_D det Φ_t = **1** ≠ 0. On U′ the order is 0.
- The proof breaks exactly where Review A says: ρ_t(η) = D′ ≠ η. Valuation preservation does not force a fixed center because v_D has **two centers** on the nonseparated X. The divisibility argument (t ↦ ord_D b_t a homomorphism killed by all n) is fine once the center is unique; separatedness repairs it. The verifier's "double origin" finite model (frame (−1,0), collapse action (1,1), order = 1 iff u = 1, i = 0, with cocycle additivity) correctly encodes this.
- Review A's secondary remarks (normality alone ≠ DVR without discreteness; order-zero determinant still allows opposite elementary exponents in higher rank) are correct and proportionate. **No misread.**

### 2.2 Prop. 3.6 & Cor. 3.10, L637–736 — CONFIRMED, both problems real
- **Finiteness wording.** U_n is the disjoint union over t ∈ (R≥1)^n of Spec C_k[P_{n,t}^{-1}]; each component is nonempty (P monic of degree |I|(n+1) ≥ 1) and there are uncountably many. "Finite locally free … over Spec k[Λ]" is false over a *single* affine base; it holds componentwise / over the coproduct base, exactly as Review A says. The root-coincidence remark (needs k ≠ 0; specialization can merge unequal phases) is also correct.
- **False initiality for ordinary cosimplicial algebras.** I reconstructed the counterexample in full. B′_n = (∏_t C_k)[P_n^{-1}] (uniform localization) is a legitimate cosimplicial C_k-algebra with all vertex images of the degree-zero equations invertible: cofaces send P_n to a divisor of P_{n+1}^{n+1} coordinatewise, degeneracies send P_{n+1} to a multiple of P_n, so the localizations are functorial; a product being a unit forces each factor to be a unit. Any B_1-algebra map from the paper's ∏_t C_k[P_{1,t}^{-1}] must fix the idempotents e_t and, by uniqueness of inverses, act as the identity on each coordinate. The element with coordinate P_{1,t_j}^{-j} at distinct times t_j (zero elsewhere) exists in the paper's algebra but in no uniform localization (b_{t_j} = P_{1,t_j}^{N−j} is not a polynomial for j > N). Specializing Q^λ ↦ 1 makes this concrete: pole orders 2j at Y = 1, unbounded. Hence the paper's object is **not initial** among ordinary cosimplicial algebras; the uniform localization is the true initial object. Review A's diagnosis and its scoping ("The open schemes themselves still work") are exact.
- **Cor. 3.10 multiplicity.** Def. 2.1 (raw text): "∆_n is a **sum, not a union** … the multiplicity is recorded." Def. 2.5 (L389–393): height ≤ h means I_t^h E ⊆ Φ_t(ρ_t^*E) ⊆ I_t^{-h}E with I_t the ideal of **Z + ρ_t^*Z**. With phase a twice, along the translated graph (t > 1, ta ≠ a) one has I_t = (Y−Q^{ta})², and Φ_t = ((Y−Q^a)/(Y−Q^{ta}))² has height ≤ 1 but **pole order 2**. The corollary's unweighted "poles and zeros of order at most h" is therefore false as written; repeated phases are in scope (Prop. 3.8: "depends only on the multiset of phases"). The verifier's telescoping "repeated phase" check (weight-multiplicity Rees gauge gives multiplicity·((j=0)−(j=n))) correctly models this. (Even distinct phases can collide at p, e.g. phases {1,2}, p = 2, giving the same failure at the graph x₂ — the defect is not an artifact of allowing repeats.) **No misread.**

### 2.3 Thm. E(3) L243–246 & Thm. 8.7 L1729–1758 — CONFIRMED; (p,D) = (2,1) is a genuine counterexample
- Raw E(3): "**for every p and D ≥ 1** … not descendable; the failure is detected at every prime ℓ | p^D − 1, and p^D − 1 is exactly the annihilator of α."
- At p = 2, D = 1: c = 1, Γ = R[x]/(x) ≅ R = Z[1/2], x = 0. A = cofibre of the **zero** map T^D → 1, so α_A = 0, α_A^⊗1 = 0, exponent e(A) = 1: A **is** descendable. Clause (3) of Thm. 8.7 ("A is not descendable") is false; the ℓ|c clause is vacuous; clause (4) holds trivially (ann(0) = R = 1·R).
- The proof itself assumes the missing hypothesis: "which is nonzero **because c > 1** is prime to p" — grep pins this clause at **L1752** (sentence begins L1751; Review A cites L1751, a ±1-line nit, logged P2). With c > 1 the construction is correct: α^⊗n = x^n ≠ 0 in (R/c)x^n, and Γ → F_ℓ[x] for ℓ|c exhibits non-nilpotent unit fibre x after derived base change. Review A's reconstruction is accurate, and its remark that 8.4 forces splitting in the c = 1 window is consistent (B = p^1−1 = 1 there).
- The verifier's "unit fibre" check ((1 % c == 0) ⟺ (p₀,d) = (2,1), gcd(p₀,c) = 1) is exactly the finite boundary certificate. **No misread; the universal quantifier is false as written, repairable by excluding (2,1).**

**Fairness verdict for C:** all three gap claims are confirmed directly against the raw text, with correct repairs proposed (separatedness; componentwise/uniform algebra; multiplicity-aware order bounds; c > 1). Review A does not overclaim: it explicitly preserves the open-scheme construction, the ∞-categorical setting, and the corrected theorem bodies.

---

## Part 3 · Adversarial proof audit of Review A's three new theorems

### Theorem I (Frobenius rank defect over finite chain rings) — SOUND, independently re-proved
**Statement check.** R finite commutative chain ring, σ any automorphism, q = |R/(π)|, ℓ = log_q|·|; T = σ^{-1}S, H = S∩T, T/H ≅ ⊕R/(π^{b_i}), b₁ ≥ b₂ ≥ ⋯ > 0 padded; claim max_{B ∈ R^{r×n}} {ℓ((σB)S) − ℓ(BS)} = b₁+⋯+b_r, optimizable with BS = 0.

**Independent re-proof.**
1. *(σB)S = σ(BT)* since (σB)σ(x) = σ(Bx); σ is a bijection, so ℓ((σB)S) = ℓ(BT). (Valid for **any** automorphism, not only involutions.)
2. *Upper bound.* ℓ(BT) − ℓ(BS) ≤ ℓ(BT/(BT∩BS)) = ℓ((BT+BS)/BS). Since BH ⊆ BT∩BS, this is a quotient of T/H; it sits inside R^r/BS and is generated by ≤ r elements (submodules of R^r over a chain ring are ≤ r-generated by Smith normal form). For each layer j, dim_{F_q}(π^{j-1}M/π^jM) ≤ min(r, #{i : b_i ≥ j}): the ≤ r bound because multiplication by π^{j-1} surjects M/πM onto that layer; the other bound because M is a quotient of ⊕R/π^{b_i}. Summing over j gives Σ_{i≤r} b_i. Note the argument never needs S ⊆ T — the intersection formulation is essential and correct.
3. *Attainment.* Project T/H onto its first r factors, embed R/π^b ↪ R by ·π^{k-b} (image π^{k-b}R ≅ R/π^b, length b). This kills H, hence descends to (T+S)/S ≅ T/H and lifts to T+S → R^r killing S. Extend to R^n: diagonalize T+S = ⊕π^{a_i}Re_i in a suitable basis (Smith over finite chain rings); a prescribed value y_i on π^{a_i}e_i satisfies π^{k-a_i}y_i = 0, so y_i ∈ ann(π^{k-a_i}) = (π^{a_i}); pick a preimage under ·π^{a_i} as the value on e_i. The resulting B kills S and has ℓ(BT) = Σ_{i≤r}b_i. ∎

**Edge cases examined.** r = 0 (empty sum, zero image ✓); r > number of positive parts (zero padding ✓); S = 0 and S = R^n (T/H = 0, defect 0 ✓); field case k = 1, π = 0 (ℓ = dimension ✓); involution sign-reversal B ↦ σB gives the absolute-discrepancy corollary ✓; "exactly as many rows as positive parts" ✓. **Non-commutative chain rings are excluded by the stated commutativity hypothesis** — correctly scoped, since Smith form and the annihilator identity ann(π^j) = (π^{k-j}) can fail there. No degenerate-rank/length counterexample exists.

**Witness hand-verification (GR(4,2), n = 4).** S = {(x,y,wx,2wy)}, B = [[−w,0,1,0],[0,−2w,0,1]]: BS = 0; ker B = S; (σB)S = R⊕2R since w−σw = 1+2w is a unit; T/H ≅ BT ≅ R⊕2R has parts (2,1); one-row optimum 2, two-row optimum 3. All confirmed by direct computation. The "hidden second layer" phenomenon (2w ≠ σ(2w) but equal reduction mod 2) is real: reduction alone misses the length-one defect.

**Census hand-verification.** F4²: 1+5+1 = 7 submodules, 5 fixed (0, whole, 3 F2-lines) ✓. F4³: 1+21+21+1 = 44, fixed 2+7+7 = 16 ✓. GR(4,2)²: by length — 1 (len 0) + 5 socle lines (len 1) + 20 free lines + (2R)² (len 2) + 5 modules R⊕F4 (len 3, each containing 4 free lines: 20/4 = 5) + 1 (len 4) = **33**; fixed: 1+1+3+6+1+3 = **15** ✓. The hardcoded census values (7,5), (44,16), (33,15) are correct.

### Theorem II (sharp L+1 iterate bound) — SOUND, all quantifiers and boundaries checked
**Independent re-proof.** With H_j = g_j⋯g_1, X_j = H_j^{-1}V: G_{ji}V = V ⟺ X_i = X_j, and z^{h(m_i+m_j)}V ⊆ G_{ji}V ⊆ z^{-h(m_i+m_j)}V ⟺ d_∞(X_i,X_j) ≤ h(m_i+m_j). Consecutive exterior vertices are ≤ L+1 apart (gap = run+1), so short exterior tests chain all exterior X_j to one X_*. Every marked vertex has an exterior vertex ≤ L away (run position t: distance min(t, L+1−t) ≤ L), so short height tests give d_∞(X_j,X_*) ≤ hm_j; the triangle inequality for d_∞ (inclusions compose with added exponents) gives all pairs. Necessity: comparison of each marked j with an exterior vertex forces h ≥ ⌈d_∞(X_j,X_*)/m_j⌉; that h suffices. ∎

**Boundary cases.** L = 0 (S empty): cutoff 1, single arrows suffice and are necessary ✓. L = 1: cutoff 2 ✓. h = 0: forces X_i = X_j for **all** pairs, equivalent to single-arrow regularity ✓ (correctly separated from h ≥ 1). Empty maximum → 0 ✓. X_* is only defined under regularity — the report quantifies this correctly ("For transport satisfying the first condition"); for h ≥ 1 the height condition itself implies exterior regularity, so no circularity. **Cyclic wrap-around:** the clock application's sharpness is the forbidden-index computation — phases 0..L−1 marked, order one at arrow 0, n-fold product has orders at indices 0..n−1; for n ≤ L all land on marked phases, at n = L+1 index L is unmarked. The verifier's "optimal" loop checks exactly this for L = 1..20 ✓.

**Sharpness witness verified.** S = {0,…,L−1}, g_0 = z,其余 1: every both-exterior interval of length ≤ L avoids arrow 0 (crossing it forces length ≥ L+1); all length-≤L height tests pass even at h = 1 (marked–exterior pairs have d_∞ = 1 ≤ h·1); the interval (−1, L] of length L+1 has d_∞ = 1 > h·0 for **every** h. So L+1 cannot be lowered to L, for regularity and for every positive integral height, in rank one. Non-commutativity is genuinely exercised by the GL2(F2) ≅ S3 exhaustive test (6⁵ arrow strings × 16 masks), which checks the contrapositive "a bad exterior interval exists ⇒ one of length ≤ L+1 exists" for the line-stabilizer predicate — a legitimate instance of the chaining lemma since "preserves the line" is exactly X_i = X_j for the transported line. The rank-one scalar test (orders −1,0,1; multiplicities 0,1,2) independently verifies incidence, height, and the minimal-height formula via prefix sums. Sound.

### Theorem III (modular kernel N/gcd(N, m(m−2)!)) — SOUND for ALL m ≥ 2, ALL N ≥ 1; no exceptions
**Independent operator recomputation.** With Dx = xD+1, D x^{-1} = x^{-1}D − x^{-2}:
- BA = D², AB = L = D² − 2x^{-2}, P = ADB = D³ − 3x^{-2}D + 3x^{-3} ✓ (all coefficients integral; this is the Darboux transform of D² with seed x: intertwining A·D² = L·A checked directly, and L(−1/x) = 0).
- P² = AD(BA)DB = AD⁴B = (AB)³ = L³ ✓; Q_m = AD^{m-2}B, Q_mQ_n = Q_{m+n} via BA = D² ✓; distinct orders + monic symbols give R-independence of {1, L^j, PL^j} over **any** base, so R[L,P] ≅ R[U,V]/(V²−U³) with no extra relations even with zero divisors ✓.

**Independent small-m action table** (c_m(n) = (n+1)(n−m)∏_{j=1}^{m−2}(n−j), g_m = m(m−2)!):

| m | c_m(n) | g_m | values at 0, m−1 | spot values |
|---|---|---|---|---|
| 2 | (n+1)(n−2) | 2 | −2, −2 | c₂(3)=4, c₂(4)=10 |
| 3 | (n+1)(n−1)(n−3) | 3 | 3, −3 | c₃(4)=15 |
| 4 | (n+1)(n−1)(n−2)(n−4) | 8 | −8, −8 | c₄(5)=72, c₄(6)=280 |
| 5 | (n+1)(n−1)(n−2)(n−3)(n−5) | 30 | 30, −30 | c₅(6)=420 |
| 6 | (n+1)(n−1)…(n−4)(n−6) | 144 | −144, −144 | c₆(7)=2880 |

All match the verifier's "action" formula. **Fixed divisor = g_m, not coefficient content:** e.g. c₄(n) = n⁴−6n³+7n²+6n−8 has content 1 but every value divisible by 8 (gcd(8,8,72,280,…) = 8). The m+1 consecutive values at −1,…,m−1 are 0 except ±g_m at 0 and m−1; since the fixed divisor of a degree-m integer polynomial equals the gcd of any m+1 consecutive values (Newton expansion / integer Lagrange interpolation), the fixed divisor is exactly g_m. The report's propagation argument (order-(m+1) difference vanishes, end coefficients ±1 units) is an equally valid route. **No non-leading-term exception:** the gcd is over *values*, correctly, in both proof and code ("content" check uses values, not coefficients).

**Kernel over Z/N.** Distinct m give distinct exponents n−m, so Σa_mQ_m acts as 0 iff N | a_m·g_m for every m ≥ 2 and a₀ = 0, i.e. a_m ∈ (N/gcd(N,g_m))R. Verified by hand at N = 4, m = 2 (kernel coefficient 2: 2c₂(n) ≡ 0 mod 4, c₂(0) = −2 ≢ 0); N = 9, m = 3 (coefficient 3); N = 8, m = 4 (coefficient 1: Q₄ itself dies). **N = 1** is trivial (zero ring); the formula holds for all N ≥ 1. **No prime-power/divisibility exception at m = 2, 3 or p = 2, 3:** char-p survivors are exactly orders 0, 2,…,p−1, p+1 (p | g_m ⟺ p|m or m ≥ p+2), count p; p = 2 gives {0,3} ✓, p = 3 gives {0,2,4} ✓. First monic loss mod p^k = least s with p^k | s!: s! = (s−1)g_s, minimality forces p|s so s−1 is a unit mod p^k, and g_m | m! excludes earlier orders ✓ (hand-checked: 2|2!, 4|4! with g₄=8, 9|6! with g₆=144, g₅=30 not divisible by 9).

**Coherence cross-check (ideal closure).** The kernel must be an ideal; indeed g_m | g_{m+n} for n ≥ 2 (p-adically, [m−1, m+n−2] contains m, compensating any drop of v_p(m+n) vs v_p(m)), consistent with multiplication by L = Q₂ and P = Q₃. The apparent g₂ ∤ g₃ is harmless because Q₁ is not in the algebra. No hidden inconsistency.

---

## Part 4 · Verifier audit (`verify_review_a.py`, 577 lines, read in full)

**No hidden float, no tautology in the core.** The `source()` AST guard forbids `ast.Pow`, `ast.Div`, `ast.Assert`, float/complex literals, and `pow` by name/attribute; the code uses only integers, `Fraction(a,b)` constructors, `//` (each use checked exact: δ(z) = (z−z^p)//p is exact by Fermat; i·C(p,i)//p = C(p−1,i−1); ceil-division (d+c−1)//c with c > 0; etc.), `comb/factorial/gcd/prod`, and shifts. I found no `/`, `**`, or float literal. Checks raise `ArithmeticError` (not `assert`), so `-O` cannot silently disable them; the `-B` requirement is enforced. The three theorem suites are substantive:
- **Frobenius:** two independent enumerations (cyclic-adjunction closure vs. intersections of ≤ n row kernels, cross-checked by "annihilator enumeration"), defect extrema by fibre counts vs. intrinsic parts for every submodule and every r ≤ n, plus all 16⁴ rows and the displayed two-row witness in R⁴. I hand-verified all three census pairs and the witness (Part 3).
- **Clock:** exhaustive GL2(F2)⁵ × masks (124,416 cases), scalar strings 3⁵ × 3⁶ with incidence/height/minimal-height equivalences, cyclic sharpness through L = 20, repeated-phase telescoping, collision CRT/discriminant, doubled-origin order model, denominator check.
- **KdV:** Ore composition verified against BA = D², L, P, stationarity, cusp; Lax identity 4[P,L] = u‴+6uu′ on monomials x^i+x^j (i,j ∈ −4..6) — I re-derived the coefficient formulas (3u′−2a′, 3u″−a″−2b′, u‴+au′−b″) independently; factorization Q_m = AD^{m−2}B for m = 2..38; action formula on n ∈ −13..m+14; content gcd over full and minimal windows; Newton divisibility; kernels for 11 moduli; **complete coefficient-tuple spectra through order 6 mod 2, 3, 4**; first-loss and survivor tests for p = 2,3,5,7,11, k ≤ 3.

**Supporting checks hand-verified:** p = 5 δ-table (δ(2) = −6 ≡ 4, δ(5) = −624, carry 570, etc.); δ addition/multiplication identities (exact polynomial identities); resonance sets {3,7}, {2,5,13}, {3,5}, {3,5,7}; cyclotomic charge (p = 3, n = 9 gives 27·(2/3) + 9·2 = 36 = (p−1)·n·v_p(n) — a nontrivial identity, correctly checked); jet multiplicities; strip balance; gamma recursion; (2+T)^{-1} coefficients (−1)^i/2^{i+1}; √2-time-label commutation failure; Bézout primary parts; U12.1 dimension excess (g+1) − (gs mod (g+1)) ≥ 1. Some auxiliary checks ("ann", "archimedean", "constant evaluations") are elementary sanity facts modeling stated observations — they are not tautological substitutes for any theorem's core.

**Coverage limitations (logged P2, not proof gaps):**
1. Theorem I is exhaustively tested only for **involutory** σ (F4 Frobenius, GR(4,2) conjugation) and chain length ≤ 2, n ≤ 3 (+ the n = 4 witness). The proof is general in σ and k; non-involutory automorphisms (e.g. GR(p^k, r), r ≥ 3) and length ≥ 3 are not machine-covered.
2. Theorem III's individual-kernel moduli list (2,3,4,5,7,8,9,16,25,27,32) contains **only prime powers**; mixed composites (6, 12, 15, …) are covered indirectly by the complete-tuple tests mod 2,3,4 plus the general gcd proof, not directly.
3. Theorem II's DVR claim is machine-tested via a finite-field line model and rank-one scalar orders; genuine rank ≥ 2 over a DVR and multiplicities > 2 rest on the proof. The report states these scopes honestly.

---

## Part 5 · Packaging recommendation — what is 100% airtight and strongest

**Tier 1 (airtight, self-contained, publishable as a standalone verified study):**
1. **Theorem III** — the strongest package. Fully elementary, completely general (all m ≥ 2, all N ≥ 1), with a clean exact formula, a sharp characteristic-p dimension count, and a sharp first-loss statement; the fixed-divisor-vs-content distinction (m = 4: content 1, fixed divisor 8) is a genuinely instructive phenomenon. Proof and exhaustive finite certificates align perfectly.
2. **Theorem I** — airtight for finite commutative chain rings with arbitrary automorphism; the GR(4,2) mixed-length witness (reduction misses a length-one defect; one-row gap 2, two-row gap 3) is a compelling concrete obstruction. Include the hand-verifiable censuses (7,5), (44,16), (33,15).
3. **Theorem II** — airtight with careful quantifiers; the L+1 sharpness witness and the minimal-height formula are exact. Package with the explicit scope statement (single discrete orbit; not integral descent at collisions, not all real times).

**Tier 1 refutations (airtight counterexamples, safe to package with the raw-text citations):**
- C Prop. 2.7 doubled-origin (with the separatedness repair); C Thm. E(3)/8.7 at (p,D) = (2,1) (with the c > 1 repair); C Cor. 3.10 repeated-phase multiplicity; C Prop. 3.6 uniform-localization initiality counterexample.
- U §12 norm-q element in Q(√−5) (mechanism only); U §16 i^*j_*K = 0 functor identification; U Def. 16.4 product-category D4 and eventually-constant D5 counterexamples; U Def. 13.3 completed-Hecke input failure.

**Tier 2 (correct but interpretive — package with explicit scoping):** U §10 "exact to within 1/k" overreach (a charge against the gloss, not the Lean theorem); U §10 omitted block clause (textual fact); Prop. 3.6 finiteness wording (componentwise repair).

**Do not package as claims about the manuscripts:** any assertion that the global theories are impossible or that the reported Lean theorems are false — Review A correctly makes neither, and the package should preserve that discipline.

---

## Findings ledger

| Sev | Item | Location |
|---|---|---|
| P2-1 | Reproduction section names `verify_ulam_shtuka_kdv.py`; the delivered file is `verify_review_a.py`. Relative links (`../t0_raw/…`) and the SHA-256 table do not resolve against this snapshot's renamed files. Fix names/paths before public packaging. | report, "Reproduction and limits" |
| P2-2 | Citation nit: "L1751 assumes c > 1" — the clause is at L1752 (sentence starts L1751); similarly the L2145–2147 gloss spans L2144–2146. ±1 line, immaterial to the mathematics. | report §1D; U L2144–2146 |
| P2-3 | Verifier coverage: Theorem I tests only involutory σ, chain length ≤ 2; Theorem III individual-kernel moduli are prime powers only (mixed composites indirect); Theorem II DVR rank ≥ 2 / multiplicity > 2 proof-only. All honestly scoped in the report; extend the exhaustive ranges if a stronger machine certificate is desired. | verify_review_a.py |

**P0: none. P1: none.** No mathematical error, misread hypothesis, tautological core check, or hidden float was found in Review A or its verifier. The three theorems survive adversarial re-derivation including all requested edge cases (r = 0, r > rank, degenerate S, L = 0/1, cyclic wrap, m = 2…6, small primes, prime powers, non-leading coefficients, N = 1). The refutations of U and C are confirmed against the raw text at the cited lines. **Verdict: CONFIRMED_SOUND**, with the three P2 packaging/coverage fixes recommended before public release.

*Limitation of this review: read-only session; the verifier was audited by reading and independent hand-computation of its critical paths, not by execution. The reported run totals and stdout hash are therefore not independently re-certified here.*
