VERDICT: FAIL
P0: 1 | P1: 0 | P2: 3

# Independent delta audit

The sharp constants and the 81D → 29D reduction withstand the audit. The blocking issue is the claim in §6 that exactly r−2 parameters remain **for each A, B and frame**. That count holds in the full space of binary forms. A fixed pair can impose additional symmetry and reduce the count to zero. The official replay passed. Two fresh mutations survived the full verifier.

Counts are by prior item, retaining the supplied severity levels. Section and line references are to MANUSCRIPT.md unless marked REPORT.md.

## 1. Disposition of the prior findings

| Item | Status | Independent evidence |
|---|---|---|
| P0.1 | CLOSED | Solved the derivation equations directly. All 314 repeated-eigenvalue trials agreed with the five disjoint branches, including both specified witnesses. Details below. |
| P0.2 | CLOSED | The rank-two example gives squared norm 8 with (n_A,n_B,n_C) = (1,3,2). Independent shifts, signed rescalings and 12 two-column tests agree with (2/27)n_A³n_B³n_C². The normalized value is 2/27. |
| P0.3 | CLOSED | Stabilizer dimensions are 36 and 52 at a double and a scalar, respectively. The smooth tangent has rank 18 with nine orthogonal normal directions. At a scalar, 27 rank-one directions span the full space. The expansion coefficients remain polynomial there. |
| P0.4 | CLOSED | The wedge vanished on 81 double/scalar diagonal samples. Positive homogeneous degree forces Φ(A,B,0) = F(A,B,0) = 0. The constant 1 refutes the unrestricted version and is excluded. |
| P0.5 | REOPENED | All 225 unrestricted evaluation matrices had the stated nullity. With A=B=0, n=6 and m=1 the invariant restrictions have nullity 0, while the claimed pointwise count is 1. See §2. |
| P0.6 | CLOSED | Two diagonal triples gave common zeros. The three separating examples gave Q₈ = 0 and squared G₉ norms 128, 96, 2592 in order. The first normalizes to 16/729. |
| P1.1 | CLOSED | Checked the right-unitary determinant correction at ranks 0–3, 378 Jordan products under an SU(3) action, and 20 full-rank sign pairs with rank-10 Jacobians. The two signs force both coefficients of the monic-division remainder to vanish on an open set. Bounded tr G bounds every lift, so compact preimages descend through the compact group quotient. |
| P1.2 | CLOSED | A zero polynomial has no first nonzero coefficient. For F ≠ 0 an exact-order cofactor is nonzero somewhere on the wall, so transposition gives the factor (−1)^m. All six permutations agreed for Q₈, R and the discriminant. |
| P1.3 | CLOSED | A C-independent invariant had zero derivative. Exact cubic differences verified all 27 components of ∇Q₈ at regular, double and scalar inputs. Checked the slot factors for Q₈^m, m=1,2,3, including all three collision pairs. For m≥1 each quotient by a single difference is polynomial. |
| P2.1 | CLOSED | Polarizing U independently gave the displayed triple product. On six dense triples the two adjoint expressions agreed with ⟨G₈,C⟩/3. The unscaled controls gave (Q₈, ‖G₈‖²) = (−4,72), (0,40). |
| P2.2 | CLOSED | Tested both allowed first-pair shears, translations of C, scalar shifts, and 18 singular cases. B ↦ B+C changed G₈ on the control. Both Gram inequalities attained equality before and after an allowed shear. |
| P2.3 | REOPENED | Theorem 6, the all-rank SU(3) quotient and V=((d₁−d₂)/2,a₃) check out. REPORT.md line 15 says “injective only on the open stratum.” The simultaneous diagonal stratum with simple ordered C also has unique representatives. See §4. |
| P2.4 | CLOSED | Generated the 24 positive coroots by simple reflections. Weyl products gave 1, 26, 324, 2652 for kω₄, k=0…3, and 273, 52 for ω₃, ω₁. Exact rational wedge rank was 273, unchanged on adjoining the control Q₈ cubic. On diag(c,c,d), (C²)₀=(c+d)C₀. Same-type radial coefficients must be summed before testing vanishing. |
| P2.5 | CLOSED | Each of the three cyclic gauges gave a nonzero 2×2 determinant for the G₉ norm grid. The G₈ grid had zero determinant in the predicted gauge. All 27 Peirce basis actions gave operator norm 1 for spin-1. The three signed terms individually attained 32/81 in squared norm. |
| P2.6 | CLOSED | Checked (8.1), affine dependence on G under colour rescaling, the span(A,C) plane perpendicular to iK, and equality after shears, shifts and rescalings. Scalar B and dependent traceless A,C give zero on both sides. The normalized circle gives 2. |
| P2.7 | REOPENED | Official 158/158 reproduced. Fresh 12/14, with two full-verifier survivors. Both are gaps in what the tests discriminate. Temporary extra assertions caught both. |
| P2.8 | CLOSED | For each script, superscript ², Arabic-Indic ٣ and a string of 10,000 ASCII nines as the jobs value gave exit 2, empty stdout, nonempty stderr and no traceback. Used --check for the runner. |
| P2.9 | CLOSED | Independently recomputed all six manifest entries and the four receipt file digests. Neither Markdown file contains a 64-hex digest. The seven-file inventory and metadata remained unchanged. |
| P2.10 | REOPENED | The implication and N1 tag are supported. The preprint locator is wrong in §8 line 391 and REPORT.md line 60. The sharp bound is Theorem 6.3, equation (6.11), page 18 of v3. |

## 2. Mathematical stress tests

### Stabilizers and κ

The scratch evaluator used recursive Cayley–Dickson doubling, Hermitian matrix basis products and rational arithmetic. It imported no snapshot code. Instead of selecting the verifier’s commutators, I wrote a trace-skew linear map in 351 unknowns and imposed the Leibniz equations on basis products. Their rank was 299, leaving 52 derivations. Appending TC=TA=0 and then TB=0 gave the two stabilizer dimensions. I used a separate dense integer B for the generic examples. The ranks test the dimensions. The group identifications follow from the half-spin stabilizer argument.

With h=(d₁−d₂)/2, the action on the column (t,s) gives (ht+(u+iv)s, (u−iv)t−hs). Its squared norm is (h²+u²+v²)(s²+t²) and its real pairing with the column is h(t²−s²)+2ust. The Gram determinant is therefore

    κ = v²(s²+t²)² + (st(d₁−d₂) − u(t²−s²))².

For V,S both nonzero this vanishes exactly when the column lies in one eigenspace. The alternative has two nonzero projections. The separate V=0 or S=0 tests are essential.

| Branch | Pair dimension | With dense B | Trials |
|---|---:|---:|---:|
| V=S=0 | 36 | 14 | 1 |
| V=0, S≠0 | 21 | 3 | 8 |
| V≠0, S=0 | 28 | 8 | 29 |
| V,S≠0 and κ=0 | 21 | 3 | 36 |
| V,S≠0 and κ≠0 | 14 | 0 | 240 |

These are trial counts including repeated controls. The 302 integer trials included s=t, either slot zero, u=0, d₁=d₂, v=0, non-aligned real blocks and near-alignment perturbations. Another 12 fractional trials used exact denominator clearing, including perturbations by 1/1009. At s=t and d₁=d₂, varying real u alone preserves alignment when V≠0. With d=(1,4,7), (s,t)=(2,1), v=0, the choices u=2 and 3 gave κ=0 and 9 and dimensions (21,3) and (14,0).

Simple-C pair dimensions gave 8,14,14,21,28 in table order. The scalar-C cases gave 28,36,52 according to the spectrum of A. The rank-0 through rank-3 colour stabilizers had dimensions 8,3,0,0. The generic pair orbit and orbit-plus-slice ranks were 44 and 54.

### P0.5 — exact ambient kernel, smaller invariant kernel

Lines 296–302 and REPORT.md line 40 need a scope qualification. On the traceless plane write f=Δ^m h. For unrestricted binary forms h of degree r, evaluation at the six labels has rank min(3,r+1). They give three projective points and Δ never vanishes there. The kernel in h is c₁c₂c₃ times the degree-(r−3) forms. In f it carries the additional Δ^m factor. I checked m=0…8 and r=0…24, including the kernel generators.

For a counterexample to “for each A, B and frame,” fix A=B=0 and any frame. Every invariant restriction is symmetric in the labels since frame permutations fix both inputs. If n=6 and m≥1, symmetry and vanishing on each wall force every difference to divide with multiplicity at least two. Hence f=kΔ². At (1,0,−1) its value is 4k, so one label determines f. The invariant kernel has dimension 0. Taking the known multiplicity m=1 gives r=3 and the text predicts 1.

This example works even if m must be the **exact global multiplicity**. Take

    F(A,B,C) = disc(C) + Q₈(A,B,C) det(C₀).

It has degree six and global multiplicity one. At the first control pair along diag(2+t,2−t,−4), Q₈=−2Δ has a simple zero and det(C₀) is −16 at t=0. The discriminant has order two. At A=B=0 only the discriminant remains. Exact interpolation confirmed these orders. As a second check, at n=4, m=0 the symmetric traceless quartics are multiples of (tr C²)², giving kernel 0 instead of 2.

The fix is to state the exact count for arbitrary binary residuals **using homogeneity and divisibility alone**. For restrictions of invariants at a specified pair and frame it is an upper bound. Determination for r≤2 survives unchanged.

### Additional independent checks

- In ten block directions, interpolation gave smooth collision orders (1,2,2,0) for Q₈, R, disc, ‖G₈‖² and scalar orders (3,6,6,4). The scalar cone and order checks agree with polynomial continuation.
- The product formula, the three square identities and seven rational phases reproduced 8/81 and the two spin-1 signs ±4/27. Exact differentiation of the squared norm in 81 coordinates at each of two representatives confirmed sphere stationarity at 2/27 and 8/81. Normalized perturbations of the rank-two representative raised and lowered the value.
- All ten G₉ pairings through degree two, the signed gradient formula, SL₂ shear and C-shear defect agreed. The positive control attained 8/9 for I,A²,B² and 8/27 for C². The quoted external G₉ supremum was outside the delta proof. I checked the supplied integer witness against the stated radical bound.
- [Fox, arXiv:2211.01073v3, p. 18, Theorem 6.3](https://arxiv.org/pdf/2211.01073v3#page=18) bounds the sectional quotient by n/2 with metric tr/n. Rescaling to tr divides the quotient by n, giving 1/2. I verified −Tr([L_X,L_Y]²)=3S(X,Y) and the mixed derivation trace identity on dense inputs. Trace Cauchy–Schwarz gives ⟨[A,B,C],Z⟩²≤S(C,A)S(B,Z). Removing scalar parts and taking a unit Z yields Theorem 11 with coefficient 1/4.

## 3. Fresh mutations and reproducibility

Each edit was made in its own temporary verifier copy. A kill required an explicit failed condition in the affected group. Both local survivors were run again without a group filter. Each returned exit 0 with all 82 checks and 2,669 items.

| Fresh edit | Killed/total | Observation |
|---|---:|---|
| κ mixed-term sign and loss of one norm factor | 2/2 | Disjoint row test and κ identity |
| Replace a projective label by an antipode and use total degree for nullity | 2/2 | Residual kernel failed at (m,r)=(0,2) and (1,0) |
| Replace a−c by b−c in Δ | 0/1 | Wrong nonzero row scalings preserve rank |
| Duplicate a Gram row in the Jacobian | 1/1 | Open-image rank fell |
| Differentiate Re δ in place of Im δ | 0/1 | Both choices have rank 10 at the chosen point |
| Reflect the real phase coordinate | 1/1 | Cubic trace failed |
| Exchange octonion axes 6 and 7 | 1/1 | Axis 7 failed |
| Relabel BC as CB and substitute AC for BC | 2/2 | Canonical labels and pair distinctness |
| Truncate odd polynomial powers from 9 onward | 1/1 | Binomial test failed at 9 |
| Swap cyclic benchmark arguments and reverse one gradient pair | 2/2 | Gauge label and signed gradient |
| **Total** | **12/14** | **2 survived, 0 exception-only kills** |

**Discriminating checks tested in temporary copies.** At verifier line 1109 the tangent iM must map to nine zeros and 3 Re δ in the last coordinate. This catches the dr-for-di substitution. At M=I the intended and substituted ranks are also different, 10 and 9. At line 1625 compare the multipliers with 2^m, (−2)^m, (−2)^m in the existing label order. At (1,0,−1) the mutant gives 1 instead of 2 for m=1. Both added checks passed on clean group copies and killed their respective survivors. The unmodified formulas are correct.

### Replay and hygiene

- `sha256sum -c SHA256SUMS.txt` gave 6/6 OK before replay, immediately after replay and at final inspection.
- `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check` gave **R4 PASS**, exit 0. Default jobs was 4. All three modes produced identical output, empty stderr and a passing source gate.
- **82/82 checks, 2,669 items**. I independently counted the registered decorators and item totals. Official mutations were **158/158 killed** across 140 mathematics, 11 workload and 7 guard mutations, with 0 survivors, 0 misattributed, 0 exception-only kills and all 82 checks covered.
- All seven original hashes, names, inodes, sizes, modes, modification and change times matched the baseline. The directory metadata comparison also passed. There were 0 `__pycache__` directories and 0 bytecode files. I deleted the audit scratch directory and verified its absence before writing this verdict. No snapshot file was changed.

## 4. Remaining items

- **P0.5** — Qualify the r−2 count in §6 and REPORT.md line 40 as the unrestricted binary-form ambiguity. The counterexample above rules out equality at every fixed pair.
- **P1** — None.
- **P2.3** — In REPORT.md line 15 use “injective on the open stratum and potentially redundant elsewhere,” as in Theorem 6. With simple ordered C and diagonal A,B, the residual Spin(8) fixes both diagonals pointwise. No other slice representative exists. This entire boundary family has stabilizer dimension 28. I also verified a redundant boundary example with A=0, where an octonion automorphism moves a slot of B from e₁ to e₂ and changes its colour Gram matrix.
- **P2.7** — Add the two discriminating assertions and regression mutants above. The official inventory result remains reproducible.
- **P2.10** — Replace both references to Fox’s Theorem 6.1 with Theorem 6.3, equation (6.11), in the specified v3 preprint. Retain N1 for the short implication.
