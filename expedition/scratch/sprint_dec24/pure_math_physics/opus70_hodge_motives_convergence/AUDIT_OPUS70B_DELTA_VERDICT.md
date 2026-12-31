VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 4 | P2: 4

# Independent delta re-audit of the Hodge theory and motives bridge

The full-cone contradiction, the continuous-kernel optimum in the stated integer dimensions and all 27 upper bounds withstand independent checking. In particular, **75 lines at cosine 1/7 in dimension 30 are impossible**. The three previously surviving edits now fail. Of 16 additional mutations, 12 failed and four survived. Three survivors change mathematical formulas. The fourth preserves the minima in every affected case.

I count the original items by their requested corrections, and count new findings separately. The four P1s below are one omitted range and three new verifier blind spots. No unmodified certificate gave a wrong numerical result. Theorem 5(c) remains conditional on the external unit inequality. I did not treat the recorded reviews as a proof of it.

## Closure of the prior findings

M denotes `MANUSCRIPT.md`, R denotes `STUDY_REPORT.md`, V denotes `verify_hodge_motives_bridge.py`, and T denotes `mutate_hodge_motives_bridge.py`. Line numbers refer to this snapshot.

| Prior item | Status | Verification |
|---|---|---|
| P1-01 | CLOSED | M:99–127,310,324 and R:7–10,47 select a maximizing sign on the cover, separate 24 from the bound on multiples and specify the full primitive lattice in the numerical test. See the standalone wording issue below. |
| P1-02 | CLOSED | M:167–175,185 and R:12 explicitly require unit vectors. The rescaled three-vector Gram matrix at V:744–746 has rank two and violates the unnormalized bound. A different range condition is missing from R. |
| P1-03 | CLOSED | M:177,189–242 defines the averaging and continuous equivariant PSD tests. The sign decomposition retains the repeated-index term. All 12 cleared polynomial pairs match independently. See the real-dimension qualification below. |
| P1-04 | CLOSED | M:179–187,349–370 and R:14 give 16 strict improvements, 11 equal floors and only a lower bound of 16 on true gaps. I reproduced every exclusion and checked four attainments. |
| P1-05 | CLOSED | M:254,262 requires a neighborhood at every base point in a flat trivialization. Differentiation in the fixed space gives transversality. The nonzero quadratic displacement in Sym² gives the strict converse failure. |
| P1-06 | CLOSED | M:256,264 and R:39 include compact support and forbid trivial legs. Density lets one move a right-hand point into a left-constant interval without crossing a leg. Hausdorff continuity joins the sides, connectedness gives constancy and the support gives zero. Taking μ = taᵢ then excludes every leg. V:1401–1415 distinguishes telescoping from the anchor. |
| P1-07 | CLOSED | M:260,266 and R:40 impose the similitude before the disjunction. Commutation with the Weil operator gives the positive metric in the Hodge branch. The hyperbolic example has q positive and unequal to 1. |
| P1-08 | CLOSED | M:296–300 and R:41 match [NSZ Theorem 1.1](https://arxiv.org/pdf/math/0502382#page=2) on anisotropy, cubic splitting and the two parabolics. The integral twists 0 through 7 and split summands in degrees 0,4,8 are correctly distinguished from the split polynomial and from g₃ vanishing. |
| P1-09 | CLOSED | M:73,140,163,308–320 and R:21–23 separate composition from the product on classes. The two sign/identity examples and one nonexistence example support the narrower conclusion. |
| P1-10 | CLOSED | V:392–396,591–622 and T:83–85. The original index swap fails both symmetry and the exact central difference. A new nonlinear edit survives. |
| P1-11 | CLOSED | V:921–923,1227–1282 and T:156–160. All entries are compared with recomputed bounds. The original edit, all 54 one-step edits and two simultaneous perturbations failed the entry comparison. |
| P1-12 | CLOSED | V:1365–1380 and T:176–178. Reversing the quadratic sign fails the new series/group check while retaining opposition. A different nonlinear edit survives. |
| P2-01 | CLOSED | M:103–111,119,336–337 cites [GPR Remark 12.5](https://www.fernuni-hagen.de/mi/fakultaet/emeriti/docs/petersson/fms_2300007_fn.pdf#page=22) and [LOP Propositions 2.1 and 2.2(ii)](https://arxiv.org/pdf/1601.01273#page=5). Reduction, ample pullback, face normalization and the simply connected cover are in place. The auxiliary SNC divisors for 2.2 can be general very ample sections. |
| P2-02 | CLOSED | M:5,79–85 and V:445–454 use the absolute value inside the logarithm and orient the equivalence by N > 0. At −1 the metric stays positive and the cup inertia reverses. |
| P2-03 | CLOSED | M:131–149,161 and V:135–148,354–372,549–564 specify the Fano signs, slots 23,31,12, [Glennie polynomials](https://msp.org/pjm/1966/16-1/pjm-v16-n1-p05-p.pdf) and invertible target. Independent matrix multiplication reproduced the witness below. |
| P2-04 | CLOSED | M:248–252,258,268–286 and R:19 use Wʲ = W₋ⱼ. V:1381–1388,1490–1497 shifts by six consistently. The mixed example has weights 2 and 4. The extension comparison is nonreal and the polarization test concerns fixed ±S. |
| P2-05 | CLOSED | M:20,127,244,258,286,334–345 and R:3,19 correctly distinguish [Looijenga–Lunts (4.10)](https://arxiv.org/pdf/alg-geom/9604014#page=29) from the [full-cone formulation](https://arxiv.org/pdf/2209.05004#page=46). Priority stays provisional. Carlson extensions and the opposition/polarization distinction receive classical status. |
| P2-06 | CLOSED | M:22–31 and R:25–33 identify the only conditional inequality, internal equiangular proofs and unused classification. M:28,256 gives the versioned definition and hypotheses sufficient for 7(d). The external review history and source revision were not independently authenticated. |

## Remaining findings

### P1

1. **Missing range in the report.** STUDY_REPORT.md:12 states the equivalence with n ≤ R without d < a². MANUSCRIPT.md:171–173 has the correct restriction. With a = 2 and d = 5 take e₁ and (e₁+√3 e₂)/2. These distinct unit lines meet the hypothesis and satisfy the index inequality, but R = −15. At d = 4 the denominator vanishes. Put a > 1, i ≠ j and 2 ≤ d < a² on the first line of the result. The subsequent bullet concerns the narrower SDP range.
2. **Hessian homogeneity goes untested.** verify_hodge_motives_bridge.py:594–596,604–620 only supplies ℓ(E) = 0 or 1. Squaring ℓ(E) in the final term passed 139/139. For ℓ(x) = x₁, q = I₂ and E = (2,0), the true Hessian is diag(12,4), while the mutant gives diag(16,8). I verified that adding −off and 2·off to the difference comparison catches it.
3. **Exponential linearity goes untested.** verify_hodge_motives_bridge.py:1366–1377 keeps the first coordinate at 0 or 1 even under composition. Replacing z²v₀ by z²v₀² passed 139/139. At z = 1 and v = (2,0,0) it gives (2,4,4) instead of (2,4,2). Adding this vector to the series test caught the mutant. Include scaled and mixed vectors or check linearity explicitly.
4. **A wrong Seidel cubic passes parity.** verify_hodge_motives_bridge.py:1173–1185 permits S−(c−2)I in the last factor of Q. This adds 4M₀. Odd-order diagonal residues shift together, including n tr Q since n² ≡ 1 mod 8. For even order the shift in Qᵢᵢ/4 is even. Thus the parity checks miss the wrong matrix, and V:1038–1041 builds spectral polynomials separately. I verified that comparing Q entrywise against −(S−cI)M₁ kills the edit. All three proposed added checks passed on the pristine temporary copy.

### P2

1. **Real dimensions in Lemma 2.** MANUSCRIPT.md:226–232 quantifies over real d but describes a sphere in ℝ^{h−1} for h = d−1. The integer-dimensional theorem is covered. For the stronger lemma define the normalized Gegenbauer polynomial with parameter (h−2)/2 and take V on [−1,1] with density proportional to (1−v²)^((h−4)/2). [DLMF 18.10.4](https://dlmf.nist.gov/18.10.E4) gives the integral. Beta moments give exactly M:230. This supplies the missing step for nonintegral h.
2. **Specify the integer parameter in the summary.** STUDY_REPORT.md:8–9 should say “for each positive integer m, after clearing denominators” and call the classes integral. MANUSCRIPT.md:111–115 does this. Arbitrary real m need not give rational classes, and arbitrary rational multiples do not give the integer divisibility step. Use “closed positive cone” in R:7 to agree with M:99.
3. **Degree wording.** MANUSCRIPT.md:312 says “exact optimum in every degree”. M:177,197–224 proves the optimum for all degrees imposed together, and for truncations including the degree-two upper test. Degrees 0 and 1 alone do not suffice. For arbitrarily large m ≥ a take p,q from M:203. Then B₁ = 0 and the degree-zero block is PSD. Say “exact optimum with all degrees imposed”.
4. **Incomplete clean-room gate.** run_r4.py:24–29,74–87 omits STUDY_REPORT.md from the host-path and tracker scan. In temporary copies, the same synthetic home path and audit number triggered both errors in the manuscript and none in the report. Add report_name() to the loop at line 78. The current report passed my separate scan. The corpus issue locators and source revision at M:26–28,39,45,47,326,351 and R:29–30,49 are visible dependency references. I distinguished these from internal audit/run IDs. A policy forbidding even issue references would require replacing them with public citations.

## Independent mathematical checks

**Theorem 4.** At M:103–107 pullback injects and scales the cubic. The abelian Picard bound and the rank-at-most-two Hessian of t·q on ker t eliminate the first two covers. At the ample rational basepoint, the normalized cubic and inverse trace matrix reconstruct the rational product. Reduced two-coordinate rank-one elements span after subtracting diagonal terms. The ample pullback forces b = c₂(X̃)·π∗ to be nonzero on the pulled-back space even if the Picard number jumps. Nefness and spanning supply one b(f₂) > 0.

At M:109–123 inverse square root in the rank-two face followed by a frame change leaves an eight-dimensional common slot. Its square relation fixes positive rational q, which rescales quadratically with w. For each positive integer m either maximizing sign works in a tie. The maximum is at least b(f₁)+m²q b(f₂). Positive degree gives semiampleness upstairs by contraposition. The smooth connected general fibre has trivial canonical and normal bundles, hence positive degree forces a K3 and degree 24. In the full upstairs numerical lattice F = rg and L = κg. One rational dual coordinate cleared of denominators gives a fixed integral ℓ killing π∗f₂ and π∗w. Thus κ divides the fixed nonzero ℓ(π∗f₁), and

> m²q b(f₂) ≤ b(f(σm)) = 24κ/r ≤ 24|ℓ(π∗f₁)|.

No uniform bound of 24 on arbitrary multiples is used. M:324 correctly tests only primitive positive-degree square-zero nef generators in the full simply connected lattice. V:675–686 checks finite family identities, while the sign choice, geometry and lattice argument are proved in the text.

**Theorem 5.** I used the printed multiplication table in sparse 3×3 Hermitian matrix products, symmetrized them, and polarized the norm by traces. In lexicographic order on nondecreasing triples the two lists were both `6 0 0 0 -6 0 0 -6 0 -2 0 0 0 0 0 0 0 0 0 0`. G₈ was diag(−6,0,6) and zero, with Q₈ equal to −4 and 0 and squared lengths 72 and 0. Equality gives 36·72²/2592 = 72. This does not prove the imported universal inequality.

**Theorem 6 and Lemma 2.** M:191–197 defines P(d,a) including multiplicities, independent switches on distinct indices, one shared switch on repeats and the normalization per pole. The products mp,mq can be used as masses. The degree-two pair test gives (1+m)(1+mP₂ᵈ(1/a)). The pointed index kernel is a Gram kernel after primitive projection for the real ample L_z. The discontinuous diagonal indicator is expressly excluded. I checked the continuous expansion against [Kuryatnikova–Vera, Theorem 2](https://arxiv.org/pdf/1904.02538#page=7) and the polynomial blocks against [Bachoc–Vallentin §3](https://arxiv.org/pdf/math/0608426#page=6). The pole is fixed, so it contributes only to degree zero. Summable diagonal coefficients, the PSD cross bound and |Pₖ| ≤ 1 justify summation.

The transverse cosines are 1/(a+1) and −1/(a−1). The repeated neighbor contributes m(cₖ+c′ₖ), while distinct neighbors contribute m cₖ(pPₖ⁺+qPₖ⁻). At k = 0 the c₀ coefficient becomes m². This recovers wᵀF₀w, mΣc′ₖ and mΣ_{k≥1}cₖBₖ with nonnegative weights. At R the split has p,q ≥ 0 and p+q = m−1. The sixth absolute moment bounds every k ≥ 6 since the complex integrand has modulus at most one.

I inspected all ten checks at V:874–916. Independently I generated degrees 1–5 by the normalized three-term recurrence as rational functions of a,d. For u = 1−t² the tail majorant I used was t⁶ + 3t⁴u/(h−1) + 9t²u²/(h²−1) + 15u³/((h²−1)(h+3)). I cleared in a,d first, then homogenized in 1+z and translated a = 5+x. Every numerator and every clearing factor agreed coefficient by coefficient with V:801–848. The nonzero term counts were

| Test | 1 | 2 | 3 | 4 | 5 | Tail |
|---|---:|---:|---:|---:|---:|---:|
| Transverse | 0 | 0 | 23 | 45 | 67 | 102 |
| Pair | 8 | 0 | 30 | 42 | 63 | 97 |

All nonzero numerator coefficients were positive, with minimum 2. Every clearing factor had positive coefficients and positive constant term. The substitution covers the half-open range and continuity gives the upper endpoint since a²−d stays at least 2. This establishes all degrees for the stated program independently of the finite sample grid.

## Appendix A and the 27 entries

**Completeness.** M:372–386 and V:930–1035 give the trace defect, the integral leading multiplier and the degree cap. In the rank-one determinant update the off-diagonal cofactors pair modulo 2. For even n the alternating adjacency matrix has vanishing odd principal minors modulo 2, giving the derivative cancellation. The inequality y ≥ 1+log|y| also holds on [−1/4,0). The product at 0 and 1 gives g ≤ δ + 2 log l. Maclaurin applies to absolute roots followed by the RMS bound. The derivative coefficients at V:1009 have the required binomial scaling. The Hermite test, sign variations for real roots and Newton sums are appropriate here. V:1122–1123 prevents an unsearched defect from certifying an exclusion.

I separately enumerated the multiplicity of x = 1 first, fixed the first two coefficients by the moments and used the looser bound l·C(g,j)·(Σx²/j)^(j/2) from AM–GM on each subset. I used rational Sturm remainders with repeated factors, rational isolating intervals and traces of multiplication modulo p. Only after enumeration did I compare the full lists with V. All **117 spectra** matched including multiplicities. The spanning inequality n > R_{d−1} held on all 16 rows.

**Parity and routes.** Expanding S² gives the mod-4 row parity rule. The negative triangle count at i has parity e+(n−3)dᵢ, giving the two mod-8 cases at M:400–404. I also checked the characteristic integrality and matrix congruences exhaustively at c = 9 for all 1,024 order-five and 32,768 order-six Seidel sign patterns. V:1160–1204 samples the matrix identities and tests the polynomial tools. V:1227–1282 supplies fourteen table checks.

| Dimensions | Independent exclusion |
|---|---|
| 20,22,24,26,33,39,40 | No spectrum passes the defect cap. |
| 14,29 | Only one exceptional root per spectrum. The absolute traces 9,45,57 are below 19,69,69. |
| 19,23,32 | Parity forces one class. The rank inequalities fail by 342 > 270, 450 > 378 and 450 > 90. |
| 31 | The zero-row identity gives off-diagonal square sum 36 and signed sum 26. The 24 allowed profiles give minimum margins 8,32,26 for (τ,ρ) = (32,9),(44,6),(38,7). |
| 36 | The maximum tr(F₁²) over 44 spectra is 8208, below 8712. |
| 38 | Over 32 spectra the minimum slack is 14869/165. Rational root intervals establish s+4νx > 0 throughout. |
| 30 | All 32 spectra fail as detailed below. |

**Dimension 30, M:424–446 and V:1094–1114,1253–1266.** The identity Q+G = G(2X−I)² gives Qᵢᵢ ≥ −7. Equality forces (G²)ᵢᵢ = 119, contradicting 123. For residue 5 the negative part has trace less than 18k when k > 0. The ordinary diagonal bound fails once, by 40, at t = 327 and p = (2X−1)(X²−3X+1). The auxiliary K has just one nonzero eigenvalue 17 and odd diagonal since Y ≡ J modulo 2. Its trace must be at least 75, giving margin 58.

For residue 1 I checked both root windows on all 14 spectra. M₁² = 32M₁+(14+2X)Q and M₁ ⪰ −(2/5)Q₊ give upper and lower bounds on the same partial trace. Substituting D ≤ ℓ+18k gives the necessary inequality 6ℓ²/5−(40+72k/5)ℓ−90k ≤ 0. I enumerated every integer 0 ≤ ℓ ≤ 75 with 675−8ℓ ≤ t. The resulting row summaries agree exactly.

| (r,k) | Count | Maximum t | Minimum margin |
|---|---:|---:|---:|
| (5,0) | 4 | 303 | 72 |
| (5,1) | 10 | 303 | 32 |
| (5,2) | 4 | 327 | 8 |
| (1,0) | 8 | 315 | 630 |
| (1,1) | 6 | 291 | 318/5 |

Thus ⌊1440/19⌋ = 75 is excluded and U(30) = 74. The other eleven dimensions use the relative floor. I separately factored the characteristic polynomials of S+7I for the four constructed systems at V:1207–1224,1273–1280. Their only positive eigenvalues are 12,14,16,24 with ranks 21,25,28,35 respectively. This confirms four attainments and leaves seven undecided by these arguments. The derived sequence, in order 14 through 40, is

`18 21 23 25 27 29 32 36 38 41 45 50 53 58 64 68 74 81 89 98 108 120 131 148 164 186 212`.

## Adversarial replay

Each edit used a separate temporary verifier copy. I ran the three prior edits and the 16 fresh edits through all 18 groups with `python3 -I -B`. Every kill returned 1 with a named failure in the intended group. Every survivor returned 0 with 139/139. There were no exception-only kills, invalid edits or misattributed kills.

| Prior edit in V | Result |
|---|---|
| 596, second term qE[i] → qE[j] | Killed, 137 passed. Central differences and symmetry failed. |
| 921, d = 14 entry 18 → 17 | Killed, 137 passed. Exact entry and floor-difference checks failed. |
| 1366, +z²v₀ → −z²v₀ | Killed, 138 passed. Exponential check failed. |

Separately, `--group table` caught **56/56** perturbations at V:1268. These were both ±1 edits for every entry, a simultaneous −,+,−,+ at d = 14,29,30,40 and alternating +1,−1 across all 27. This sweep overlaps the prior d = 14 edit. I did not count it among the 16 fresh formula tests.

| V line | Fresh edit | Observed result |
|---|---|---|
| 596 | ℓ(E) → ℓ(E)² in the last term | Survived, Hessian blind spot |
| 395 | Reverse the second stencil direction | Killed, minimal and index differences |
| 1366 | zv₁ → zv₁² | Killed, exponential composition |
| 1377 | y+z → y−z | Killed, group law |
| 1366 | z²v₀ → z²v₀² | Survived, linearity blind spot |
| 832 | Drop j = 3 in the envelope | Killed, independent sample comparison |
| 803 | a²−2 → a²−3 in BD | Killed, both certificate rows and sample comparison |
| 826 | C(k,2j) → C(k,j) | Killed, both certificate rows and sample comparison |
| 1174 | −c−2 → −c+2 | Survived, wrong Q |
| 1180 | Remove n from n tr Q | Killed, odd-order congruence |
| 954 | Divide by current pivot instead of previous pivot | Killed, small defects and spectral checks |
| 1113 | 90k → 89k | Killed, subset margins |
| 1089 | 2(room−w) → 3(room−w) | Killed, zero-set profiles and table |
| 1110 | Last coefficient of [4,−12,4] → −4 | Killed, exceptional subset and table |
| 1113 | Drop ℓ = n from the minimum | Survived, equivalent minimum on this input set |
| 1107 | 6k−1 → 6k+1 | Killed, subset margins and table |

The endpoint edit leaves the minimizing value unchanged here. In the residue-1 cases the smallest allowed ℓ is at least 45 and k ≤ 1. The quadratic is strictly increasing there, and the lower endpoints are below 75. I have not counted this as a fourth code defect. The published 197-mutant statistic is correct for its own suite.

## Replay and custody

I ran the required command in the read-only snapshot with CPU only.

```text
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4
R4 PASS: 139 checks, 197 mutants killed, 3 modes, 24 usage tests
```

Exit 0. The regenerated receipt matched byte for byte. R4_RECEIPT.json:2–46 and run_r4.py:103–166 give 139/139 checks, 14,901 items, 18 groups, 197/197 killed, 0 survivors, 0 misattributed, 0 exception-only and 0 invalid. Each program's stdout was byte-identical across `-I -B`, `-I -O -B` and `-I -B -W error`. Independent AST inspection of all three Python files found no assert statement, inexact numeric literal or true division. The bad examples at run_r4.py:29 are strings used to test the gate. I found no floating arithmetic in the certificates, host path leak or internal audit number in the supplied bundle.

`sha256sum -c SHA256SUMS.txt` passed **6/6 before replay, after replay and after the adversarial tests**. Independent hashes of all seven files including the manifest, directory inventory, modes, sizes, modification and change times matched. There were zero `__pycache__` directories and zero `.pyc` files. The snapshot remained untouched. I removed the entire temporary audit directory, including scripts, verifier copies, logs and scratch dependencies, and verified its absence.
