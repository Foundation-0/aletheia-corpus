# Native Lean receipt for Herbert’s E₅ benchmark

Roy D. Herbert, *Continuity and the Birch–Swinnerton-Dyer Problem*, Zenodo 25838980, 31 December 2026. Local reproduction of Table 2, row 5.

**Verified.** Lean 4.37.1 compiled [the standalone module](HerbertBSDBenchmarkE5.lean) and replayed it from a fresh kernel environment. Both commands returned 0. All 213 explicit theorem declarations, including 34 private lemmas, have dependency reports. 15 are axiom-free. The others use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The [independent Python verifier](verify_herbert_bsd_e5.py) passed three isolated modes byte for byte.

**Scope.** The finite certificate proves the three candidate abscissae and excludes proper divisors given the canonical-height parents. The rank and finiteness conclusions are conditional on classical inputs. The order-one conclusion for Sha additionally requires the strong coefficient identity. The audit corrects the family wording at TeX line 190 and the cutoff domain at lines 398–400.

## Reproducibility

The working directory was `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980`. The toolchain reported Lean 4.37.1, x86_64-unknown-linux-gnu, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, Release. SHA-256 values are for the recorded bytes. The compiled object is temporary. The complete text outputs are embedded below.

| Artifact | SHA-256 |
|---|---|
| `HerbertBSDBenchmarkE5.lean` | `187078f459c0c182c69bc52075d5076bf43bacc5e7bf136c683e16e2d38c549f` |
| `verify_herbert_bsd_e5.py` | `be03fcbd215102c1685b53624a152feb1a1495147593c31241e5a3b47ee31eb6` |
| `Continuity_and_the_BSD_Problem.tex` | `aa71d49def4cd662f87177257c9b1b8f90b48de6598828fc617f1a849bb89c22` |
| `HerbertBSDBenchmarkE5.olean` | `81f12dee55972bf90028a33b373abf88f6c775921b0b3d7fedbde373a0800f43` |
| `compile.out` | `ebde249cab1557a77116563183c3e42fa0f7156345c63301a3096759a8034db9` |
| `default.out` | `bf19b59a4693ae8480d6ca8d8f8f1a6f5d0f9ed55cf5853f8a183fe9bb84133a` |
| `empty streams` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

```sh
mkdir -p /tmp/herbert_bsd_lean_check
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/herbert_bsd_lean_check/HerbertBSDBenchmarkE5.olean HerbertBSDBenchmarkE5.lean
LEAN_PATH=/tmp/herbert_bsd_lean_check python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh HerbertBSDBenchmarkE5
```

| Command | RC | stdout bytes | stderr bytes | Warnings and errors |
|---|---:|---:|---:|---:|
| lean -o | 0 | 19015 | 0 | 0 |
| leanchecker --fresh | 0 | 0 | 0 | 0 |

Resource admission was retried during contention without bypassing the guard. The only compiler output was the requested dependency inventory. The checker produced no text. This replay uses Lean’s own kernel.

## Reading the result

The Lean file uses only `Init`. The development has two distinct levels. It proves exact algebra, finite computations and logical implications in the kernel. Applying those implications to analytic functions, elliptic curves, bundles and Hilbert spaces requires the interpretations and parent facts listed below. There is no construction of the primitive current, global arithmetic operator, general BSD theorem, or unconditional determination of the odd-primary order. This is a local native proof receipt for the stated models. It does not change the archive, candidate IDs, controller state or certification status.

### Table 2 and theorem inventory

Each namespace below starts with `Herbert.`. The full dependency transcript at the end also indexes the individual helper lemmas.

| Paper | Kernel results | Required interpretation or external parent |
|---|---|---|
| §2, A–B | `Cover.pointwise`, `compose`, `overlap`, `faithful`, `monoid`, `irreducible`, `exactRoots`, `join_congr`, `cyclicBijection`, `average`, `liftCompose`, `recover`, `adjointPair`, `adjCompose`, `isometry`, `projection` | Normalized lifts restricted to rational turns. `CircleLift` supplies existence, linearity and uniqueness for `classification`. Roots use cyclic indices. The isometry preserves Kronecker pairings of signed modes. `Haar` supplies separation, pullback invariance and splitting for `haarRecovery` and `haarComposition`. Topology, bundle classification, Chern classes, completion and the Hilbert basis interpretation remain external. |
| §3, C–D | `Crossing.schur_expansion`, `schur_two_by_two`, `crossing_coefficient`, `crossing_iff`, `scalar_double`, `two_sided_zero`, `directed_order`, `no_odd_order`, `positive_contraction`, `one_sided_witness` | Recursive cofactor determinants over rational formal series, with arbitrary ordered finite bases. The Schur correction holds for any middle matrix, hence an inverse when available. The full coefficient proof factors powers of t directly. Exact order means all earlier coefficients vanish and this one is nonzero. The finite invertibility test is determinant nonvanishing. Positivity uses rational quadratic forms, with a separate scalar polynomial odd-order theorem. `Fredholm` supplies analytic elimination, complementary invertibility, the compressed derivative and the finite inverse test to `fredholmCriterion`. |
| §4, E | `Curve.phi`, `psi`, `doubleX`, `doubleY`, `reverse`, `chord`, `exceptionalChord`, `liftDual`, `exceptionalLift`, `quartic`, `support`. `Local.fermat`, `supplementaryTwo`, `twoNonSquare`, `minusOneNonFourth`, `quarticTwo`, `quarticTwicePrime`, `quarticPrimeThree` and the three `noPadic*` results. `Descent.finitePlaces`, `rankBound`. | Rational affine charts with nonzero denominators. `Prime35` is the residue and divisor definition of primality, with concrete `three` and `five`. Coherent residues define `Padic`. No quadratic reciprocity input. Geometry at exceptional points, group and Kummer laws, local valuations and passage from a local squareclass to primitive coordinates remain external. |
| §5, E | `Descent.linear`, `coordinates`, `dimension`, `witnesses`, `primeWitness`, `images`, `indexFormula`, `rankOne`, `primary`, `shaTwo` | D is the coordinate map with rows 00100 and 00010 in the printed order. The inverse coordinate maps identify its kernel linearly with three bits. All 32 distinct vectors are counted. `Kummer` and `KummerFive` connect representations to arithmetic. `MordellWeilIndex` supplies the isogeny index law and the rank formula under the root test. `SelmerExact` supplies quotient exactness and the two composite laws on Sha. |
| §6, F | `Analytic.atanh3`, `taylor`, `constants`, `rationalBrackets`, `vanishing`, `kBounds`, `E1`, `tail`, `derivative`. `Comparison.rankEquality`, `oddSquare`, `benchmark`. | `Mellin` specifies the conductor scaling, π bracket, modularity/sign, split with additive Euler factors, Hasse and geometric tail estimate, transcendental inequalities and simple-zero rule. The inequalities work over ordered fields. `ClassicalSha` records Gross–Zagier–Kolyvagin, Cassels–Tate and Cauchy's theorem. |
| §7, G | `Curve.homogeneous`, `Height.tangent_identity`, `duplication`, `cancellation`, `height_bounds`, `reduced_step`, `all_steps`, `telescope`, `height_interval` | Integer arithmetic through finite telescoping. `HeightLimit.below u v n a b` represents a/b ≤ exp(3·4ⁿ H). Its limit comparison rules are assumptions. Convergence and the identification with a canonical height are external. |
| §8, G | `Height.window`, `square_conditions`, `exhaustive`, `search_iff`, `third_stage`, `certificate`, `comparison`, `bounded`, `exclusion`, `indivisible`, `Comparison.primitive`, `Height.good_counts`, `torsion_divides`, `torsion_order`, `discriminant`, `small_discriminant`, `local_tests`, `local_factors`, `period_substitution`, `period`, `factor_normalization` | `CanonicalParent` supplies affine non-torsion coordinates and fourth-power transport of cuts under quadraticity and torsion invariance. `primitive` uses a rank-one decomposition and nonzero free coordinate. `TorsionParent` supplies prime-to-p injectivity and two-torsion interpretation. `TateParent` supplies minimality and algorithm implications. `PeriodParent` supplies real component volumes and change of variables. |
| §9, H | `Spectral.schatten_threshold`, `central_exponents`, `schatten_iff`, `no_fixed_vector`, `det_three_nonzero`, `reciprocal_good_product` | `PrimeBlocks` supplies Weil singular values, prime summability, norm contraction and the convergent exponential representation. Fredholm/Euler product matching is explicit. Operator invertibility via Neumann series and the nonnormal trace-norm inequality require classical theory. |
| §10, I | `Spectral.even_factor`, `odd_numerator`, `trace_roots`, `trace_parity`, `stride_two`, `even_modes`, `odd_coefficients`, `odd_quotient`, `odd_unique`, `exponentiate_odd`, `odd_tail` | Formal coefficient identities hold in every degree. Absolute convergence, Euler logarithms, exponential laws and integral comparison are inputs to the analytic interpretation. |
| §11, I | `Spectral.second_moment`, `first_order`, `first_coefficient`, `half_residue`, `bad_factors`, `benchmark_projection`, `benchmark_positive` | `Leading` stores integer order and nonzero coefficient. `AnalyticContinuation` supplies modularity, bad and odd units, symmetric-square nonvanishing, the zeta pole and continued product identities. The residue rule and signs are explicit inputs. |
| §12 | `Comparison.heightLower`, `periodLower`, `arithmetic`, `ratio`, `rationalCap`, `kappaRatio`, `squared`, `comparison`, `smallSquare`, `conditionalOrder`, `benchmark` | `LogHeight` transfers log bounds to the real height. The positive root and integral > 1 enter explicitly. Only the named `StrongBSD.coefficient` identifies the ratio with the natural number n. No integrality is inferred from an interval. |

## Independent exact replay

Python 3.14.8. Each command returned 0 with empty stderr. Both comparisons with the first stdout via `cmp` returned 0. The three outputs have the same 1080 bytes and SHA-256 shown for `default.out`. An AST scan found no assert statements.

```sh
python3 -I -B verify_herbert_bsd_e5.py
python3 -I -O -B verify_herbert_bsd_e5.py
python3 -I -B -W error verify_herbert_bsd_e5.py
```

```text
2  finite covers 576, CRT 359, averages 7200, compositions 7020000, modes -64..64
3  symbolic Schur, orders r and >=2r (r=0..3), adverse sign and polarization
4  symbolic isogenies and reduction, 13 family primes through 97, p=3,5 exhaustive mod p^3 (mod 125: 15000 pairs/class)
5  D: 32 vectors, ker=8, dim=3, descent indices 4 x 2, conditional rank 1
6  analytic arithmetic: E1 > 17/20, tail < 2800/1881, conditional 1/5 < L' < 109/20
7  resultant identities, projective charts mod 8 and 3125, gcd | 2500, height factors 676/104
8  saturation 3081 pairs -> [(-4, 1), (25, 4), (-5, 9)], all excluded, M3=62425319345774489875576913540908007654663493663770881
8  counts 4,8; torsion 4 conditional on reduction, Tate inputs, conductor arithmetic
9  Schatten exponent test: central S1/S2 fail, m>=3 pass
10 symbolic odd projection, 601 pairs through degree 24, 23 good primes <=97
11-12 order 2r-1, conditional ratio in (0,981/280), Sha=1 only under the stated classical and strong coefficient hypotheses
PASS exact independent checks. No classical parent or BSD identity certified.
```

The verifier shares no routines or runtime data with Lean or the C++ programs. It checks symbolic polynomial identities, exact rational inequalities and finite witnesses. The determinant expansions in Python cover r=0 through 3. The finite prime-family tests run through 97, with exhaustive primitive congruences at 3 and 5. Arbitrary-rank and all-prime quantifiers are established by the Lean proofs within their stated domains. Neither implementation evaluates a transcendental L-value or constructs the arithmetic groups.

## Forensic reading of the TeX

Line numbers refer to the archived 550-line TeX. Adjacent lines of the same derivation are grouped. I checked the internal arguments against the checkpoint, intake and the five supplied programs. This does not independently verify the external literature or unpublished Atlas. All 14 entries of the supplied SHA256SUMS manifest matched. **Two changes matter for interpretation** at lines 186–190 and 398–400. Neither alters the E₅ conclusion.

| TeX lines | Finding or tightening |
|---|---|
| 1–56, 57–74, 75–91 | Front matter and Fig. 1 correctly separate the motivating current from admitted mathematical structures. Keep the full x-height pairing in (2) throughout. The factorial matters for general r. |
| 92–108 | Valid with a normalized continuous lift. Add that continuity extends additivity from rational to real arguments, and equal characters have equal normalized lifts. Irreducibility means nonunit and positive degree. |
| 110–116 | Transition compatibility works for nontrivial bundles. In cyclic indices the inclusion is i ↦ ni and the quotient is j ↦ j mod n. Multiplication is ni+mj, which differs from the ordinary pair of remainder maps. The Chern class rule and completions use separate background theory. |
| 118–129 | The formula for the adjoint holds almost everywhere for L² classes. Each of the m sheets contributes 1/m. The zero vector differs from the constant mode. The lifted subspace is essential. |
| 131–145 | Isolation is needed only when 1 belongs to the spectrum. The orthogonal complement reduces A(0) by self-adjointness. Invertibility persists by openness. Specify that both eliminators are identity plus square-zero finite-rank perturbations, so their Fredholm determinants are one. |
| 146–153 | Both off-diagonal blocks are O(t), so their product through the inverse is O(t²). Line 139 should say “coefficient of tʳ”. It need not be the first nonzero coefficient if B is singular. The r=0 and scalar t² cases check. |
| 154–160 | Two real signs force each diagonal derivative to vanish. In a complex Hilbert space use Hermitian polarization. The bound ≥2r by itself does not exclude every higher odd order. For the latter use nonnegativity of the scalar determinant and the leading sign. The directed witness works with B=I, D=I on 0≤t≤1. |
| 162–171 | Both scalings and signs check. The affine proof of the composite excludes x=0 and y=0. At the latter, X=0. Extension as morphisms, the exceptional points, and the group law belong to the geometric parent. |
| 173–175 | Vieta uses multiplicities. With c=0, remove the simple root zero before applying it. The lift with z=y/s and X=a+2s²+2z, Y=2sX gives y, the other sign gives −y. “Dual inverse” here means a preimage. Nonzero product excludes a zero denominator. |
| 177–183 | Use v(x)=0 separately. If negative, 2v(y)=3v(x). If positive away from b, 2v(y)=v(x). The exceptional class b is a unit there. For each excluded class choose a rejecting place, giving finitely many tests for a fixed finite domain. Identification with Selmer needs Kummer theory. |
| **185–190** | Explicitly require an **odd prime**. With x=d(U/V)² take N=yV³/(dU) on the nonzero chart. Normalize U,V so one is a unit. For d=2 the first reduction forces p dividing both U and N. The second costs two digits, hence modulus p³. For d=2p, modulus p² suffices. In both residue classes the Gauss sign is negative since ⌊p/2⌋−⌊p/4⌋ is odd. For 3 mod 8, −1 is nonsquare. For 5 mod 8, −1 is square but cannot be fourth power since (p−1)/4 is odd. |
| **190, 193–204** | Replace “Only 1,p remain locally admissible” with “the admissible set is contained in {1,p}”. For 3 mod 8 even p fails. N²=p(U⁴+4V⁴) forces (U²)²+(2V²)²=0 mod p, impossible for a primitive pair. This sharpens the conditional rank bound to zero in that subfamily. At 5 the rational point (5,25) settles the remaining class. “Both local Selmer groups” should read “both global isogeny Selmer groups defined by local conditions”. D describes the joint kernel in chosen coordinates. |
| 206–211, 212–234 | The missing index correction is indeed one because φ(5,0)=(0,0). The exponent shift by two counts the full rational 2-torsion. The two obstruction quotients vanish in the appropriate opposite isogeny sequences. Iterating triviality of the kernel of doubling does not require finite Sha. Fig. 2 places P and all three roots correctly. |
| 235–247 | The completion k⁻ˢΓ(s)L gives the factor k when L(1)=0. Integration by parts contributes 1/(kn), so the leading 2 and the division by n are correct. Exponential decay justifies the operations under the modularity and sign inputs. |
| 249–256 | Additive factors kill all multiples of 2 or 5. Pairing at 3 and 7 cancels, with x=0 contributing zero. The bound on prime powers uses the geometric sum of Frobenius monomials. Then d(n)≤2√n. Taylor terms j=0,…,6 are sufficient at 1.98. The displayed 2800/1881 is correct. |
| 258–267 | The cubic is a lower bound on [0,1]. Strictness follows from positivity on the omitted intervals. The atanh partial sum is 204679241074/140765284215 > 29/20. The exact integrated cubic and both derivative margins check. |
| 268–278 | The conclusion on classical finiteness uses Gross–Zagier–Kolyvagin. Cauchy's theorem excludes even order, and Cassels–Tate supplies a square. Checkpoint §J supersedes earlier open-finiteness wording in §I and intake G/I for this classical consequence. The continuity-first question remains open. |
| 279–285 | Correct for primitive signed coordinates. When u=5w and w²+v² vanishes mod 5, both w,v are units, so v₅(G)=3. Lean first bounds d by divisibility into 10000 via (u²+cv²)²−(u²−cv²)(u²+3cv²)=4c²v⁴ and a rescaling at 5. The mod 8 proof removes excess factors of 2. Python independently checks two resultant identities and both primitive charts mod 8 and 3125. |
| 287–297, 298–315 | The factor 1/3 is the geometric sum beginning at 1/4. Signs of the two defects are correct. The full x-height convention is necessary. Python encloses logarithms with positive series and a geometric tail and checks every plotted rounding at lines 304 and 309. The plotted decimals are not outward enclosures. |
| 317–318 | Prime-to-characteristic injectivity does not immediately bound every primary component at a single prime. If t is the torsion order, t divides 4·3ᵃ and 8·7ᵇ for some a,b. Their gcd is 4. The roots and infinity exhaust torsion, and 6≠0 excludes P. |
| 320–325 | Combining the lower bound for Q with one quarter of the upper bound for P yields the stated twelfth power. For y=r/s, (rv²)²=s²·v·u(u²−25v²). The two factors v and u(u²−25v²) are coprime, hence separately square. Positivity uses non-torsion. |
| 325–332 | The square denominator restricts its positive square root to 1,…,6. Lean proves this reduction and checks the finite implication by kernel reduction, then constructs witnesses with ordinates 6, 75/8 and 100/27. Python visits all 3,081 pairs and uses rational tangent doubling. All yield M₃=62425319345774489875576913540908007654663493663770881. The comparison reduces to M₃⁹>2500⁴·676. It excludes proper divisibility even after a torsion translate. |
| 333–344 | Δ=10⁶ and valuations six pass the minimality size test. At 2, a₆=−24 and b₈=4·3·(−24)−(−22)²=−772. At 5 the three roots are distinct. With the Tate rules, the conductor is 2⁵·5² and the Tamagawa product is 8. |
| 345–351 | Both branches cancel the 2 in dx/(2y) on the identity component. Translation doubles this integral. The substitution contributes 2/√5. The net 4/√5 and arithmetic factor 8/4²=1/2 are correct. |
| 354–364, 365–377 | Take finite m≥1. At or below σ=1/2 the formal sum diverges, and the operator is unbounded below that threshold. Interpret the norm display as the summability test there. At σ=1 the exponent m/2 excludes m=1,2. Fig. 4 correctly marks strict endpoints. The nonnormal assertion specifically uses trace-norm duality. |
| 378–383 | The good determinant is B/L. The det₃ logarithm removes the first two powers. A geometric majorant on each compact subset of σ>5/6 controls the remainder. The operator norm is at most 2^(1/2−σ) for σ>1/2, giving a Neumann inverse. The obstruction applies to direct blocks only. |
| 386–397 | The middle symmetric-square eigenvalue p supplies ζ_good(2s−1), so division removes it. The z² coefficient is 2p−a². Keep the Euler products in their common absolute domain before continuation. |
| **398–400** | Add “integer P≥2”, as in checkpoint §I2, or use ⌊P⌋ in the integral comparison. For real P=29/10 the sum starts at 3. Convexity and the trapezoid bound give sum ≥ ∫₃^∞ x^(−3/2) dx + 3^(−3/2)/2 = 13/(6√3). Its square 169/108 exceeds 40/29, the square of 2/√P. This refutes the intermediate comparison as a real-cutoff assertion, without affecting convergence. |
| 402–410, 411–425 | Specify the quotient (1+az+pz²)/(1−az+pz²). Its logarithmic derivative multiplied by z has numerator 2az(1−pz²). The factor 2 applies to the full quotient. All 23 traces through 97 and the displayed roundings on lines 418–419 pass. Finite point counts do not control the central prime sum. |
| 428–439 | Nonvanishing at the boundary is essential to pass from positive real values to a strictly positive limit. The argument 1+2t gives residue b/2 in t. Meromorphic continuation uses the quotient identity along a connected continuation domain, without choosing a central log branch. |
| 440–465 | Use signed order, including −1 at r=0. Subtracting the simple second-moment zero gives 2r−1 and halving gives the logarithmic residue. For E₅, b=(1−1/2)(1−1/5)=2/5 and B=1. The 5 in the denominator follows. Figure 6 illustrates the decomposition. |
| 467–475 | Five positive atanh terms at 9/11 give log 10>9/4. The Taylor lower bound at 2 gives exp(2)>36/5, whose fourth power exceeds 2500. For the upper E₁ estimate split at 1 and use 1/u≤1 above 1. Degree four at 8/5 and 1 suffices for the log and inverse-exp bounds. The height, period and ratio constants all pass. In fact any positive square below 4 equals 1. |
| 477–487 | With positive S and exp(2D), the common factors cancel. Squaring ΩH/2 explains 20. The quotient is the square of the analytic/arithmetic ratio. Concluding a fourth power requires the coefficient identity. |
| 488–503 | Table 2 correctly leaves the global operator, independent finiteness and sign unresolved. The receipt addresses the named finite and conditional obligations. It cannot promote an analytic or arithmetic parent into a kernel proof. |
| 504–520, 521–550 | The historical no-certification statement concerns the archive. All five finite checks are consistent with the independent replay. The C++ height program takes absolute coordinates and computes the gcd via 2500. This is justified by sign invariance of the maximum and the separate divisor theorem. Its assertions, and several other C++ checks, would disappear under NDEBUG. Python uses explicit failures. The bibliography identifies external dependencies, including internal records outside the archive. |

## Complete compiler stdout

<details>
<summary>All 213 dependency reports in source order</summary>

```text
'Herbert.Cover.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.compose' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.monoid' depends on axioms: [propext]
'Herbert.Cover.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.exactRoots' depends on axioms: [propext]
'Herbert.Cover.crt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.adjointMode' depends on axioms: [propext]
'Herbert.Cover.liftCompose' depends on axioms: [propext, Quot.sound]
'Herbert.Cover.recover' depends on axioms: [propext, Quot.sound]
'Herbert.Cover.adjointPair' depends on axioms: [propext, Quot.sound]
'Herbert.Cover.adjCompose' depends on axioms: [propext, Quot.sound]
'Herbert.Cover.isometry' depends on axioms: [propext, Quot.sound]
'Herbert.Crossing.extS' depends on axioms: [Quot.sound]
'Herbert.Crossing.shift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.shift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.shift_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.shift_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.step_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.mul_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.shift_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.order_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.expand_map' does not depend on any axioms
'Herbert.Crossing.det_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.weight_append' depends on axioms: [propext]
'Herbert.Crossing.det_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.negative_linear_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.right_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.expand_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.det_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.weight_mask' depends on axioms: [propext]
'Herbert.Crossing.row_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.crossing_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.crossing_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.double_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.diagonal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.two_sided_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.directed_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.mm_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.schur_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.schur_two_by_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.scalar_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.det_eye' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.squares_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.squares_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.positive_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.one_sided_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.horner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.no_odd_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.join_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.cyclicBijection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.projection' depends on axioms: [propext, Quot.sound]
'Herbert.Cover.sheet_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.average' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Cover.haarRecovery' does not depend on any axioms
'Herbert.Cover.haarComposition' does not depend on any axioms
'Herbert.Crossing.conv_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Crossing.fredholmCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.psi' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Curve.frac' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Curve.slope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.doubleX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Curve.clearY' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Curve.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.doubleY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.exceptionalChord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.liftDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.exceptionalLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Curve.support' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.subCriterion' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.mm' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.mpow' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.notDvd' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.prod_append' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.prod_perm' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.intervalPerm' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.prodUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.prodScale' depends on axioms: [propext, Classical.choice]
'Herbert.Local.fermat' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.negOneOdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.supplementaryTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.sign_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.unitPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.unitCong' depends on axioms: [propext]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.fourthFLT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.twoNonSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.fourthNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.minusOneNonFourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Prime35.square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.firstStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.quarticTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.oddValuation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.quarticTwicePrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.minusOneNonSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.quarticPrimeThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.Padic.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Local.noPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.noPadicTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.noPadicTwicePrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.noPadicPrimeThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Local.three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.linear' does not depend on any axioms
'Herbert.Descent.coordinates' depends on axioms: [propext]
'Herbert.Descent.dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.finitePlaces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.primeWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.indexFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.rankBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.images' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Descent.primary' does not depend on any axioms
'Herbert.Descent.shaTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.tangent_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.duplication' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Height.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Height.parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.height_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.reduced_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.third_stage' does not depend on any axioms
'Herbert.Height.certificate' does not depend on any axioms
'Herbert.Height.window' does not depend on any axioms
'_private.HerbertBSDBenchmarkE5.0.Herbert.Height.square_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Herbert.Height.square_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Height.sqrt_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Height.finite_search' does not depend on any axioms
'Herbert.Height.exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.search_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.all_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.height_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.good_counts' does not depend on any axioms
'Herbert.Height.three_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.benchmark_not_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.torsion_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.torsion_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.discriminant' depends on axioms: [propext]
'Herbert.Height.small_discriminant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.translate_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.local_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.local_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.period_substitution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Height.factor_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.atanh3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.vanishing' does not depend on any axioms
'Herbert.Analytic.rationalBrackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.HerbertBSDBenchmarkE5.0.Herbert.Analytic.squareStrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Herbert.Analytic.kBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.E1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Analytic.derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.schatten_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.central_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.schatten_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.no_fixed_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.det_three_nonzero' does not depend on any axioms
'Herbert.Spectral.even_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.odd_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.tr_step' does not depend on any axioms
'Herbert.Spectral.pairInd' does not depend on any axioms
'Herbert.Spectral.trace_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.trace_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.stride_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.even_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.odd_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.odd_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.odd_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.exponentiate_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.first_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.half_residue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.benchmark_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.reciprocal_good_product' does not depend on any axioms
'Herbert.Spectral.bad_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.benchmark_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Spectral.odd_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.oddSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.smallSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.rankEquality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.heightLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.periodLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.rationalCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.conditionalOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.kappaRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.squared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.benchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
'Herbert.Comparison.primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
