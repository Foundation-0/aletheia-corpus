# Batch 3 | Proofs and audit trail

Paths below are relative to the sprint root. Evidence from this run is in [replays](replays/). Verdicts compare with the target as delivered. They do not assert publication priority, endorse external proof claims or attribute mathematical errors to a model. The GLN log's last usage record actually includes **both** versions. The new results below are paper proofs with exact checks where indicated. The Lean replays cover the original statements only.

## 1. A(27,6,11) ≤ 65,719

**MISSED_LEAP · pure_math_physics/opus27_exact_coding_bounds.** The main report §§0,4,5.2,5.4 and `verify_coding_bounds.py:591–672` need a distinction. A feasible dual proves an upper bound. It cannot certify that no better dual exists. No matching primal accompanies C08–C11. Also §5.2's “max” is incompatible with its own decrease from 228.999 to 207.4. Adding constraints gives an upper bound by the **minimum**, with equality requiring proof. The 11 actual dual identities survive the check, including symmetry and zero pivots, as do the four explicit tight examples. The separate permutation checker verifies nine conjugacy-scheme duals and six constructions.

C10 quotes 66,078 and its three-point certificate floors to 66,079. The earlier local `astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/deliverable/lean/Records.lean` already has `A_27_6_11` at 65,756 using projection size 8. We reproduce that limit and cut **another 37** via disjoint pairs. No table bound, solver tolerance or linearity assumption enters the proof.

### Distance distribution

For a nonempty code of M eleven-subsets let B_s count ordered pairs at Johnson distance s divided by M. Thus B_0=1, B_1=B_2=0, Σ B_s=M. Write

    E_s(j) = Σ_i (−1)^i C(j,i) C(11−j,s−i) C(16−j,s−i)
    v_s = E_s(0),   D_j = Σ_s E_s(j) B_s/v_s.

Here and below impossible binomial choices give zero. D_0=M and D_j≥0. For a direct proof take j disjoint ordered pairs of ground points and multiply the j differences of membership indicators of a word. Call the function h. For fixed X sum h(Y) over words at distance s from X. A pair not separated by X gives cancellation by swapping its entries. Otherwise flip i pairs and choose the other deletions and insertions off the pairs, giving E_s(j)h(X). Average h(X)h(Y) over uniformly permuted pairs. By transitivity the average equals E_s(j)/v_s times the strictly positive mean square of h. Summing over the code gives a mean square of a sum, proving the sign.

Let y_1,…,y_11 be `Y[1:]` in [coding.py](coding.py). Their sum is 66078 and v_s+Σ y_j E_s(j)=0 for s=3,…,11. Hence

    Σ_{j=1}^{11} y_j D_j = 66079 − M.

### Two simultaneous integer counts

Set C=C(27,8)=2220075, L=C(19,8). Choose S uniformly among eight-subsets and T uniformly among eight-subsets disjoint from S. Set X=#codewords containing S and Y=#containing T. Each has mean μ=165M/C. For a codeword pair at distance s the number of choices of S inside both is C(11−s,8). The number of ordered disjoint choices, one inside each, is

    P_s = Σ_i C(11−s,i) C(s,8−i) C(11−i,8).

Indeed i points of S are in the intersection. The second word has 11−i points still available. For j=0,…,8 put

    f_j = C(11−j,8−j) C(19−j,3) [C(27,j)−C(27,j−1)] / C(27,11)
    g_j = f_j (−1)^j C(8,j)/C(19,j).

For every s=0,…,11 the script checks Σ f_j E_s(j)=v_s C(11−s,8) and L Σ g_j E_s(j)=v_s P_s. These finite identities suffice. Summing against B_s/v_s gives E[X²] and E[XY] after multiplying by M/C. Since f_0=g_0=165²/C, centering deletes j=0. With t=19/68 the largest ratio (f_j+t g_j)/y_j for 1≤j≤8 is H=800/86411, tied at j=1,2. Therefore

    (1−t) Var(X) + (t/2) Var(X+Y)
       = Var(X)+t Cov(X,Y) ≤ (M/C) H (66079−M).

For any integer random variable Z with mean u and fractional part r, E[(Z−⌊u⌋)(Z−⌊u⌋−1)]≥0 gives Var(Z)≥r(1−r). Put a=165M mod C and b=330M mod C. A necessary condition is

    (1−t)a(C−a) + (t/2)b(C−b) − H C M(66079−M) ≤ 0.

At M=65720 the left side is **531063658125/1156 > 0**. Deleting words excludes every larger size. [Exact output](replays/coding.py.plain) also checks every integer through 66079, and t=0 independently recovers 65756. Passing this inequality at 65719 does not construct a code.

**Next strike.** Formalize P_s by counting ordered disjoint tests in the local26 Lean library. Add intersection sizes 1 through 7 and optimize nonnegative mixtures before pursuing another three-point run.

## 2. The CSS code, quaternary split and W(188,w)

**SHARPENABLE · codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188.** The two primary package READMEs are under `audit/pr{A,B}/pkg`. The original run log ends mid-work. The brief's Track C is a separate order-188 weighing matrix problem. The binary CSS example has check weight **6**, column weight 3 and length 192. Its matrices have ranks 90,90, giving k=12. The two weight-14 witnesses in `lean/TrackA.lean:241ff` give upper bounds. The Python search in `scripts/pydist.py` visits 57,063,286 X nodes and 49,062,489 Z nodes through weight 13. A minimum logical cannot have a proper kernel subword, since either that subword or its disjoint complement would be a smaller logical. A nonzero syndrome forces at least one further bit in the chosen failed check, and one bit fixes at most three failed checks. Thus branching above the minimum bit and the ceiling prune are complete for this lower bound. The partial group census is separate.

The 3,490 distinct cells give 143 exclusions, 136 direct and seven by extension. I reparsed all 135 saved HTML pages using `scripts/parse_codetables.py` and matched the JSON byte for byte. There are 127 improved cells against that snapshot, 26 below length 200. The seven original triples (n,k,d) are

    (160,11,111) (187,10,133) (196,7,143) (204,7,149)
    (212,7,155) (228,7,167) (249,7,183).

The package README understates their proof status. In `opus08_verify.py:408–514` each extension has a full split certificate at (n+1,k,d+1). Diagonalize the Hermitian form on the message space over GF(4). Nonzero norm means odd weight, since every nonzero scalar has norm 1. A nonzero Hermitian form has a nonisotropic vector by varying the scalar in a cross term, so orthogonal splitting works even in characteristic two. At rank h the even count including zero is 4^(k−h)(4^h+(−2)^h)/2 by the even-minus-odd product. At rank 0 append zero, at rank 1 append the sole diagonal coordinate. All weights become even, so an odd lower bound d rises by one, preserving dimension. This closes all seven without external bounds. `LPPart.lean:252` gives the conditional semantic lemma. The shipped `CertData.lean` contains 136 direct noCode declarations, not seven instantiated extension theorems.

The old verifier increments “strict” whenever the ordinary tag is not infeasible. [quaternary.py](quaternary.py) supplies the missing direction. It maximizes nonzero mass capped at 4^k−1 with rational simplex pivots, adding violated MacWilliams rows, then checks the sparse solutions independently by expanding (1−z)^i(1+3z)^(n−i) for every supported i including zero. [All 22 primal distributions](replays/quaternary.py.plain) are feasible for ordinary Delsarte. E.g. [116,7,≥83] has nonzero masses 139886/15, 14861/3 and 10518/5 at weights 83,92,93. These are LP witnesses only.

**Track C boundary and next strike.** No W(188,w) certificate occurs here. In a single group-developed matrix the constant vector forces w to be a square. In the usual two-circulant complementary construction AAᵀ+BBᵀ=wI the row sums force w=x²+y². Of the 39 order-188 entries in sibling `door75_weighing_butson_legendre_wave2/frontier/residual.csv`, only 14 survive the latter test (enumerate 0≤x,y≤13). For instance 183 fails modulo 4. Do not apply this argument to negacyclic blocks without a constant eigenvector. Prioritize seven instantiated extension proofs and the rank-one bridge. For W use four length-47 complementary blocks on the rejected cells.

## 3. FMM | a mixed integral set has at most 12 terms

**MISSED_LEAP · play2_open_frontier/fmm_rigidity_lean.** Read `deliverable/FmmRigidity/{Gauge,Q444,Unimodular444,Data444}.lean`. The original upper bound 32 and its equality case survive. For the published orbit let A be the original 32 integral terms, B the remaining 16. The new statement concerns integrality of **outer products**, so also bounds integral-factor sets.

The six-factor trace obstruction extends to any two permutations σ,τ of a selected list of indices. Take the trace of the ordered product of U_i V_{σ(i)} W_{τ(i)} over that list. Intermediate basis changes cancel, the final conjugation preserves trace, and each term contributes all three scalars once. Every expanded monomial regroups as one outer product entry per term. Thus a noninteger trace forbids simultaneous integrality. In the stored scaling U2,V2,W1 one tests divisibility by 4^length.

[core.py](core.py) rechecks the 256 two-term traces (scaled value 8) and finds two disjoint K₁₆,₈ components. Using B on both sides excludes all A. Otherwise the selected B belong to one group of eight and only sixteen A remain possible. On those 24 vertices, for each distinct triple meeting B, enumerate both cyclic orders of U and all 6×6 assignments for V,W. A nonzero residue modulo 64 forbids that triple. Each component gives 384 forbidden AAB triples and 256 ABB triples.

For each of the 255 nonempty subsets of the eight B vertices discard triples containing an unchosen B, then delete the selected B from every remaining forbidden triple. An empty forbidden set rejects this choice. On the remaining A vertices a forbidden set contained in the candidate forces deletion of at least one member. Branching on all such deletions is exhaustive by induction on candidate size. The maxima in the resulting relaxation are

| Selected B | 1 | 2 | 3 | 4 | 5–8 |
|---|---:|---:|---:|---:|---:|
| Remaining A at most | 10 | 8 | 8 | 8 | 0 |

Thus a mixed set has size ≤12. Any integral set of size ≥17 lies wholly in A. No attainability at 12 is claimed. The script also compares all 32 A triples entrywise with `TcoreRank/Data.lean:termsA` after scaling. **Next strike** is to check the surviving 4+8 patterns with length-12 traces and then seek an attaining rational gauge.

## 4. Tcore | an elementary obstruction to rank 14

**SHARPENABLE · play2_open_frontier/fmm_tcore_lean.** `TcoreRank/Model.lean` defines TB=T444−TA and verifies the selected core table. `SNF.lean` supplies split embeddings. `Lower.lean:211–264` and `Summary.lean` prove the 14 lower bound and, with the witnesses, upper bounds 17 integral/binary and 16 dyadic. The companion `fmm_tcore_attack/ASTRA_PLAY2_TCORE_REPORT.md` already reports exact 17 via a separate search. This proof strengthens the short argument independently of that search.

Suppose T=Σ a_i⊗b_i⊗c_i has 14 binary terms. For an invertible contraction M_x=Σ_{a_i·x=1} b_i c_iᵀ, its support has size at least 8. On any three-dimensional subspace with all seven nonzero contractions invertible, summing gives ≥56 and each term contributes 0 or 4. Equality forces every functional nonzero on that subspace and every slice there supported on exactly eight terms. Thus the active column matrices B,C are square invertible with M_x=BCᵀ. In particular

    c_iᵀ M_x⁻¹ b_i = 1    whenever a_i·x = 1 on such a slice.

From the table [core.py](core.py) enumerates all 255 nonzero x, all independent triples of invertible points with their seven sums invertible, and obtains 16 subspaces covering 52 points. Only 89 possible a survive the nonzero restriction. For each a and every nonzero b, intersect bit masks of c satisfying the displayed equation at all active points. There are 6,216 possible triples, with just 41 distinct first factors of binary rank 6. In particular **every first factor annihilates byte 19**, but the table gives M₁₉≠0. Contradiction. Hence binary rank ≥15 and by reduction integer rank ≥15, also for TB. This uses inverse matrices in addition to weights. **Next strike** is to use the off-diagonal conditions c_iᵀ M_x⁻¹ b_j=0 on shared tight slices at rank 15.

## 5. Krawtchouk zeros | valuation beyond parity

**SHARPENABLE · play2_open_frontier/opus56_krawtchouk_zero.** The definitions and parity guard are in `KrawtchoukZero/Basic.lean` and `Parity.lean`. `Offset.lean` and `Thue.lean` reduce offset seven to divisors of 23296. The direct oracle covered 1,673,711 conjecture-region triples with zero hits. [PARI/GP replay](replays/gp.out) of `search/thue_seven.py --require-gp` used thueinit flag 1 and recovered exactly (2,47,21) and (3,14,5). The default axiom audit fails as disclosed in the current README. With the documented choice allowance it passes, 60 of 101 source theorems using choice.

Let n=A+B, r=v₂(n)≥1 and 1≤A≤k≤n with A<2^r. Suppose at least one of A,k is odd. If δ=1+v₂(A)+v₂(k)−r≠0, then

    v₂(coeff A B k) = v₂(C(n,k)) + min(0,δ).

Expand (1+x)^n(1−2x/(1+x))^A. Dividing by C(n,k) gives terms (−2)^j C(A,j)C(k,j)/C(n,j). The first two valuations are 0,δ. Relative to term 1 the j≥2 valuation is

    j−1−v₂(j)+v₂(C(A−1,j−1))+v₂(C(k−1,j−1))−v₂(C(n−1,j−1)).

The last binomial is odd since n−1 ends in r binary ones. At j=2 one numerator binomial is even, and j−1>v₂(j) for j≥3. This proves uniqueness of the least valuation. In particular n=2^r, 9≤A≤k, 2k+9≤n and either index odd give a whole nonvanishing region even though C(n,k) is even. [coding.py](coding.py) checks 16,944 instances. **Next strike** is the both-even cancellation between terms 1 and 2. The full conjecture stays open.

## 6. OreStrong | classification of every double cover of K_{p,q}

**MISSED_LEAP · play2_open_frontier/opus56_n2_frontier.** The universal report and `OreStrong/{Basic,Cover,Universal}.lean` give pullback, L_exact, and the surjectivity guard for the Ore bound. Here p,q≥1. Label the sheets 0,1 so a left sheet x over i joins the right sheet x⊕s_ij over j. Sheet relabelling adds row and column bits. Normalize the first row and column to zero, obtaining S.

**Claim.** The strong index is pq exactly when rank₂ S≤1. Otherwise it is at most pq−1. Rank zero gives two disjoint copies. Rank one gives precisely the connected L blow-ups, up to the order of the parts.

Indeed S=uvᵀ in rank one, with both bit types present on each side. Merging vertices of the same type and sheet leaves the 8-cycle with successive multiplicities |u₀|,|v₀|,|u₁|,|v₁| repeated. The proved L_exact applies. If rank ≥2 take a nonsingular binary 2×2 minor and adjoin the zero row and column. On these three rows the column patterns modulo the constant vector are three distinct elements of the four-element quotient. Translating by the missing class via row flips leaves the three nonzero classes. Column flips and reordering now give zero diagonal and ones off diagonal. So the three diagonal base edges have three mutually free sheet-zero lifts and three mutually free sheet-one lifts. Use two colours there instead of three and retain each other base edge's own colour on both lifts. This saves a colour. [clocks.py](clocks.py) checks all 16 normalized local patterns.

**Next strike.** Pack edge-disjoint diagonal triples in the base. Each disjoint triple saves one colour using its own palette, even if the witness minors overlap elsewhere. This concerns double covers, leaving the general Ore conjecture open.

## 7. EIM-1 | all periodic quadratic states by two Smith factors

**MISSED_LEAP · play2_open_frontier/opus56_eim1_cert_math0.** The archive's rational law in `lean/Eim1Cert/PeriodLaw.lean:455` uses a reduced p/q, a valid Run and positive length. The verifier's `year` uses exact signs in the quadratic field and tested 30,840 cases. Combine this with the conjugate strip of `phi_keystone/PHI_KEYSTONE_EXPLORATION.md §4` and the depth computation in `definition_convergence`.

Put β²=mβ+1, β>1, m≥1 integral, c=β−m=1/β, R=ℤ[β]. For q≥1 consider the greedy map x↦βx−⌊βx⌋ on q⁻¹R∩[0,1), and write y for the conjugate of x. **Exactly q² states are periodic**, one per class modulo R. Their precise domain is

    0≤x<c,   −β<y<1       or       c≤x<1,   1−β<y<1.

For digit d the conjugate moves to −cy−d. The strip [−β,1] maps into itself and the distance to it contracts by at least a factor c each step. Hence the orbit is eventually periodic by discreteness of the two-embedding lattice in a bounded rectangle. A cycle lies in the strip. The endpoint 1 forces x=1. Equality y=−β would require previous y=1. When x'≥c, the preceding digit is ≤m−1, so y'>1−β. This proves necessity. The displayed domain is forward invariant by the same inequalities.

Two domain representatives differing by a+bβ have conjugate difference a−bc. Thus |b|(β+c)<β+2, forcing |b|≤1. The b=0 case forces equality. After swapping, b=1 leaves only real differences c or c−1. The latter forces conjugate difference −β−1, excluded. The former has difference −β with the upper real point in x≥c, also excluded. Each class admits a starting representative by subtracting an integer. Multiplication by β permutes the finite quotient since β is a unit. An eventual cycle therefore visits the starting class, proving existence. Uniqueness gives the bijection.

Write βⁿ−1=a+bβ, g=gcd(a,b), D=|a²+mab−b²|. For n≥1 the multiplication matrix has rows (a,b),(b,a+mb) and Smith factors g,D/g. Consequently

    #Fix(n,q) = gcd(q,g) gcd(q,D/g).

The rational section contributes gcd(q,g), recovering the original grid. For m=1,n=4,q=5 the factors are 1,5, giving five fixed states but only one rational. [clocks.py](clocks.py) independently enumerates all representatives and iterates 2,880 parameter triples. **Next strike** is to formalize the domain bijection, then obtain exact period counts by divisor inversion.

## 8. GLN | quantifier guard

**SHARPENABLE · portals_dec29_gln_pnp/opus56_gln_audit.log.** Read the final record, `OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md §§4,5,7`, the raw challenge and comparator, and `gln_audit/audit_gln_challenge.py:328–422`. The replay finds 3,858 comparator targets, 29 Results declarations and 516 sorry occurrences in targets (419 theorems, 10 lemmas, 87 instances). The lexical index misses three generated completion instance names. It is no proof checker. In `raw/mit_gln_challenge.lean:37634–37637` the unconditional final conjunct is literally `_root_.RiemannHypothesis`. The target ends in sorry.

The phrase “This contains Ramanujan” at report line 313 needs qualification. `IsCover` at 15347–15351 plus model existence at 23274 gives equality with unitary spectra **cofinitely**. A cofinite equality of rank-one multisets is unchanged if one replaces {1} at one place by {2}. Thus the spectral equality alone cannot give the every-place norm assertion, still less temperedness of all local parameters. This is a counterexample to the quantifier inference, not a constructed eigenform. The separate `Ramanujan` at 23632, targeted at 37630, explicitly asks for the stronger conclusion. **Next strike** is a typed projection of the cofinite corollary and a separate local compatibility lemma for each exceptional place. No global conjecture is certified here.

## 9. Door 5 | two meanings of uniqueness

**DEFECTIVE · portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward.** The defect is localized to `OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md §5.1`. For compact real actions its absolute-irreducibility equivalence fails. Let H be generated on ℝ² by the quarter-turn J with rows (0,−1),(1,0). Conjugating a real symmetric matrix with entries (a,b,b,d) gives (d,−b,−b,a). The invariant positive forms are exactly positive scalar multiples of I. Over ℂ, J has eigenlines for ±i. The corrected criterion for compact real groups is **real irreducibility**. Against one invariant inner product, another is represented by a positive commuting self-adjoint operator, whose eigenspaces are invariant. Conversely an invariant proper subspace permits independent rescaling on it and its orthogonal complement.

Separately, boundedness of orders is a uniform statement. At a single level any two full lattices have finite mutual index in their intersection. A6 interpreted pairwise that way cannot imply a uniform bound. The report's own triangular orders with basis E₁₁,E₂₂,ℓ⁻ᵏE₁₂ have index ℓᵏ over the initial order, finite for each k and unbounded together. Even in the split semisimple case **literal** uniqueness can fail. The Iwahori order with lower-left entry divisible by ℓ is contained in M₂(ℤℓ) and its distinct conjugate by diag(1,ℓ). It is generated over ℤℓ by its compact unit group for odd ℓ, using diagonal sign changes and elementary shears. Retain the uniform boundedness theorem of Prop. 5.2 via the trace dual or last radical power. **Next strike** is to put one bound outside the order quantifier and separate the representation and order predicates in Lean.

The chain classification is unaffected. In the companion DOOR5 report §5A a sufficiently small dilation walks from x down into the left-constant neighbourhood of y in the same band, so the old state persists at the cut. Adjacent splitting bases give matched depths, which glue by depth and need not give a global basis. I checked `verify_shtukacondition_moduli.py` (24,418,543 tuples), the optimizer, rollout and 1,011 forward checks. `AxiomaticShtukaCore.lean` proves the abstract propagation and conservation lemmas. The [Mathlib replay](replays/Targets.log) verifies the triangular theorem without sorryAx but confirms four disclosed placeholders at lines 103,112,119,125 of `OPUS56_AxiomaticShtukaTargets.lean`.

## 10. LPI378 | many simultaneous summands

**SHARPENABLE · lpi378_math_anti_prior_search.** The deliverable's `AntiPriorChartObstruction.lean:266,294,347,429,790` proves the two-family frontier, product deficit, balanced and cropped cases and support duality. `WHY_PEEL_AND_THEOREMS.md` explicitly leaves the final local colour identification and tie count to the paper argument. Both enumeration paths reproduce results.json.

Use r≥2 labelled families of legal Zeckendorf words, every choice jointly carry-free. In the full window [0,F_{n+2}) the exact size region is

    ∃ a_i≥0 integral,  Σ a_i=n+1,   size_i≤F_{a_i+1}.

Necessity for nonempty families follows from pairwise disjoint touched sites on the n+1 vertex path. Compressing the sites of a family to consecutive sites preserves its matchings. Conversely partition into consecutive blocks and take arbitrary subfamilies of their matchings. Here compatibility means pairwise cross compatibility even if an empty family is allowed.

For n+1≥2r, all sizes ≥2, and **every** F_{n+1}<N≤F_{n+2}, the maximum product and sumset size are

    2^(r−1) F_{n+4−2r}.

Replace any two block sizes a,b>2 by 2,a+b−2. The product strictly increases by F_{a−2}F_{b−2} on that pair. Place the r−1 two-site blocks at the high end. They use zero and a singleton each, which survive every allowed cutoff. The low block survives in full. The supports decode all summands uniquely. For n+1<2r there is no such nontrivial box. **Next strike** is to count all cropped ties by placing the unique possible long block and testing its maximal alternating word.

## 11. Definition convergence | sharp loss at any rank

**SHARPENABLE · definition_convergence.** The T3 lattice experiment in `verify_definition_convergence.py:881ff` minimizes a two-line gap over sampled primitive generators. `DefinitionPhiQuotient.lean:1157–1202` checks the specific gap and doubling. The following sharp formula explains which frames can lose that much.

Let an integral nonsingular r×r map over a discrete valuation ring have ordered Smith exponents e_i. At depth n set h_i=min(n,e_i). For independent primitive columns v_i of V let δ=v(det V) and let loss be the sum of truncated line contents minus Σ h_i. In rank r≥2 its **maximum at prescribed δ** is

    min(δ, r h_r − Σ h_i).

Use Smith coordinates. Replacing e_i by h_i preserves each truncated content, and primitivity bounds each new content by h_r. The sum of column contents is at most the determinant valuation Σ h_i+δ of the truncated diagonal times V. For equality take last column the last unit vector u_r and columns u_r+π^d_i u_i for i<r. The determinant cost is Σ d_i and the gain is Σ min(d_i,h_r−h_i). Fill the capacities in any order, putting excess cost on one column. This recovers the −2 gap at depths (0,2) and δ=2. Matched ramification scales the entire formula. **Next strike** is a Smith-coordinate lemma for the actual truncated index, with δ as the pairing correction budget.

## 12. Phi keystone | exact conductor penalty

**SHARPENABLE · phi_keystone.** `PhiKeystone.lean` proves the algebraic identities, while §4 of the exploration and `verify_phi_keystone.py:896ff` handle suborder periods. For h odd, t=φ^h, f=F_h, and q≥2 let d be the ambient order of t modulo q. Then the period in ℤ[t] is

    d · f / gcd(f, F_{hd}/q).

Write t^d=A+Bφ. We have q|B, f|B and A≡1 mod q. A return at dr is exactly qf dividing the φ coefficient of (A+Bφ)^r, because ambient return already holds. At a prime p dividing both q and f, A is a unit. With b=v_p(B), the linear term has valuation b+v_p(r). Terms j≥2 have valuation at least jb+v_p(r)−v_p(j), strictly higher for odd p or b≥2. For p=2,b=1, q and f both have valuation one, and one squaring supplies the missing factor of two while odd powers fail modulo four. Primes outside the overlap require nothing extra. This gives the displayed multiplier with no second rank-of-apparition search. [clocks.py](clocks.py) checks 1,089 pairs. **Next strike** is a Lean proof of the local valuation step, including the dyadic boundary.

## 13. Baez PMP1 | minimal trace input for purity

**SHARPENABLE · portal_baez_pmp1.** Read both analyses, `sanity_pmp1.py` S5 and `astra_pmp1_exact.py:200–252`. Replay recovered 162 smooth models, 324 held-out counts and 56 false accepts among 119 leading-block passes. The quartic (q,a,b)=(3,2,0) has witness X³−4 with value −36. The OPUS findings' diagonal N₀ shorthand needs S₀=2g, not an extension-field count.

For **monic real** P of degree 2g with P(X)=X^(2g)P(q/X)/q^g, q>0, the first **g** power traces suffice, sharply. Newton's identities recover the first g coefficients, reciprocity the rest. Write P=X^g H(X+q/X) by subtracting matching leading terms successively. Let u_j be power sums of the g roots of H with multiplicity, u₀=g. Test two g×g matrices indexed from 0 through g−1 for positive semidefiniteness,

    (u_{i+j}),    (4q u_{i+j}−u_{i+j+2}).

The first form sums f(y)² over roots y. A nonreal pair permits conjugate values i,−i and zero elsewhere by real interpolation on distinct roots, giving a negative value. For real roots, the second form permits isolation of each distinct root and is PSD exactly when y²≤4q throughout. This is equivalent to both roots of X²−yX+q lying on the circle of radius √q. Repeats and endpoints are allowed. Higher u_j come from H, requiring no further point counts. The report's family X^(2g)−cX^g+q^g for integral q≥2 with c=0 or 2q^g+1 agrees through trace g−1 and splits purity, proving minimality. **Next strike** is two small PSD certificates derived from the same g counts. This is a finite reciprocal-polynomial criterion only.

## Replay ledger

The original Python invocations used PYTHONDONTWRITEBYTECODE=1 and python3 -I -B, capped at 60 seconds per process. [Status](replays/status) retains failed first attempts as well as retries. The successful invocations are identified by script basename, and the outputs use the same name plus .out.

- CSS/F4 combined and both package checkers passed. The package stdout hashes match their respective READMEs. The snapshot parser wrote [its copy](replays/parsed.json) only here.
- Both coding verifiers passed. The full mutation run hit 60 seconds. Running unchanged checker and mutator copies on one certificate per process recovered 4×36 + 7×34 + 5 distinct kills, counting the repeated five source tests once. See the eleven .mutations files. The permutation suite rejected 195/195.
- The coefficient oracle passed on retry. root_search ran self-test, curve_factor ran its default checks, thue_seven ran both without GP and with the required GP. Isolated system Python lacked SymPy, so the curve and Door 5 forward check retries used a private environment with cached SymPy and mpmath. GP 2.19.0 was extracted locally from the Arch archive package, checked against pacman's SHA-256 dd5dcec90b6f856e65be998befc6c47b0f5c3dcff6e3829a28142b1aa1d71986.
- EIM-1 passed 24 checks and rejected 50 mutations. The GLN scanner, all four Door 5 checks, LPI378 run_all and verify_exact_oracle --check, definition and phi verifiers, phi fault suite and both PMP1 scripts passed. Definition and phi stdout match their shipped JSON byte for byte. The old PMP1 sanity script includes a numerical S6, excluded from exact evidence.
- Clean source copies used Lean 4.37.1 for the two FMM libraries, OreStrong, KrawtchoukZero, Eim1Cert and the combined CSS/F4 package. See [Lean status](replays/leanstatus) and individual .leanlog files. The first two FMM audits checked 508 and 299 constants. OreStrong checked 381. EIM-1 checked 661 theorems. KrawtchoukZero's strict failure and [permitted set](replays/choice.log) are recorded separately. The standalone Init files for Door 5, LPI378, definition and phi also elaborated under 4.37.1. The definition axiom inventory changes with version. At the stated 4.36.0 [it matches exactly](replays/definition436.log), while 4.37.1 introduces choice. The Door 5 Mathlib targets used 4.36.0. No independent fresh leanchecker run or replay of unrelated large searches is implied.
- Run `bash replay.sh` from this directory to check the four witnesses. [Hashes and parity](replays/new.log) record SHA-256 of each source and its stdout. OPT, plain and warnings-as-errors use the same data. The scripts require no third-party package. The two data readers resolve their paths relative to this directory.
- [Input digest manifest](replays/inputs.sha256) pins 173 study inputs including the exact tables, certificate sources and comparator. Verify it from the sprint root with `sha256sum -c pure_math_physics/astra93_fallback_batch3/replays/inputs.sha256`. The combined CSS/F4 [build](replays/opus08_sub200_qldpc_f4_w188.leanlog) finished all 14 jobs. In the logs `deliverable.leanlog` is EIM-1.
