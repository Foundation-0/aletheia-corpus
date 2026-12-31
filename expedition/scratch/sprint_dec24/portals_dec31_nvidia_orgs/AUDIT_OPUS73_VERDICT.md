VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:5

# Independent audit of polynomial Spin(3), chirality and CSS homology

**Decision.** The mathematical results of Theorems 1–15 withstand independent verification under the conventions below. I found no lower-degree counterexample to Theorem 10. I verified the outer-edge counterexample to distance preservation for every requested distance and colour. The original seal replays. I would hold public release until the two P1 issues are fixed. The package contains a recoverable account identifier, and a fresh passing receipt can accompany false statements of the central results.

I count one finding per underlying issue. P0 denotes a failed central result or invalid original replay, P1 a material release or verification issue, and P2 a narrower proof, attribution, reporting or diagnostics issue. These severity definitions are my assessment. No priority or universal provenance guarantee follows from this review.

## Findings and fixes

| ID | Evidence and consequence | Recommended change |
|---|---|---|
| P1-1 | `run_r4.py:39–45,184–191` splits the forbidden words into string fragments. Constant folding reconstructs 21 tokens, including an exact match to the local account basename and project-like labels. The scan sees zero literal matches. The account appears as a blacklist entry. Its presence still defeats the requested anonymity condition. The receipt itself is outside the runner's six-file text scan. | Keep private exclusions outside the distributed files. Scan all release bytes and folded strings from a separate release process. Do not distribute the exclusion list. |
| P1-2 | `verify_spin3_homology.py:2230–2256` checks tagged facts and a numeric allowlist. Every untagged integer up to 20 is allowed, and larger tokens can appear out of context. `run_r4.py:189–191,240–249` checks novelty-token presence and can replace its own reference hashes. Nine false prose edits and two weakened checks passed fresh seals. This contradicts the opening assurance in `STUDY_REPORT.md:3` that all statements are rechecked. | Generate the bounded claims and formulas in both texts from checked structured statements, or compare them to reviewed templates. Retain a separately trusted reference for source and narrative changes. Add the surviving tests below. Describe which claims still require proof review. |
| P2-1 | The generality claimed in the limits paragraph for Theorem 13 exceeds the dimension argument at `MANUSCRIPT.md:213–215`, which cites a finite table. Incidence counts and Euler characteristic alone also omit local manifold checks. | Add the general rank and all-triangles argument below. Check connectivity and vertex links for each constructed disc. |
| P2-2 | Theorem 6 needs “odd under inversion” or “homogeneous of odd degree” in its last sentence. An inhomogeneous polynomial of odd total degree can have a constant term. Theorem 7 concerns triples. Theorem 12 offers exactly one **type** of certificate, potentially several witnesses. The free dimensions in the study report can be mistaken for four-point dimensions. | State these qualifications explicitly, including the fixed origin in Theorem 10(a) and the difference between a nonzero polynomial and a universal chirality detector. |
| P2-3 | The provisional tag for Theorem 8 covers significant uncited precedent for T4 and T5. The older source has a different quartic factor. See the attribution check below. | Cite the precedent, mark known subclaims N0 and separate the combined ladder, normalizations and corrected expression. |
| P2-4 | In `mutate_spin3_homology.py:304–320,382–385`, an early baseline failure can leave no `documents` entry. I reproduced `KeyError: 'documents'` at line 319 after changing the Jacobian. In `run_r4.py:149–154,232–243` one failed JSON parse discards both summaries, the mode message is unconditional, and even a failed write replaces the receipt and sums. | Return on baseline failure before tracing. Preserve separate child errors and report actual mode comparisons. Stage new seals only on success. Store failed diagnostics separately. |
| P2-5 | Verification scope needs several small corrections. The final angle test at `verify_spin3_homology.py:1232–1236` checks a squared length, with incorrect slope comments. The Padé interval check at 1302–1305 samples a grid. The last mathematical check compares canonical serializations, while R4 compares raw bytes. The seven rotations at `MANUSCRIPT.md:154` have repeated denominators. | Check the signed derivatives symbolically, use monotonicity on the interval, attribute byte equality to R4, and say “seven rational rotations.” Clarify that the d=3/5 pair and cycle loops use the X convention and the rank proof covers both. |

## Custody, exactness and independence

The snapshot contains seven manifested payloads plus the manifest. SHA-256 of `SHA256SUMS.txt` was `7cb73dd9ed88139a4c523c9faec753059add30647f5f47c711cf5c4f6932fede`. I used CPU only, with CUDA visibility empty and bytecode writing disabled, under Python 3.14.8. I ran

```sh
sha256sum -c SHA256SUMS.txt
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
```

Both original-snapshot replays passed. **7/7 SHA OK** before and after, **PYCACHE=0**, 38 checks, 52,489 reported cases, 126 facts, three matching interpreter modes, receipt and sums identical. All 137 mutations were rejected at their assigned checks, comprising 78 data, 47 source and 12 text changes. No survivors, misattributions, bad anchors or exceptions on the original baseline. The case count includes comparisons and explicit loop counts. It does not count independent theorems.

I examined all seven payloads and the manifest. The three scripts have zero AST assertions, floating or complex constants, float/complex names or true divisions. JSON parsing with duplicate-key and inexact-number rejection succeeded for both JSON files. A disposable instrumented verifier checked 257,282 exponentiation results, including the potentially inexact negative-integer-exponent route. None was float or complex. The arithmetic paths use integers, fractions and exact coefficient pairs. This finding concerns mathematical arithmetic, excluding interpreter and process scheduling internals. Raw scans found no literal local account, host path, email or comparable host identifier. Folded strings fail the stronger test in P1-1. I saw no vendored library or evidence of copied implementation. A snapshot without source history or an exhaustive comparison corpus cannot establish complete absence of copying or classify every project-like string as public or private.

I wrote independent Python calculations using integer and rational coefficients, including Gaussian pairs, exact polynomial dictionaries, fraction-free elimination and binary linear algebra. They imported no bundle module. I used the JSON as data for separately checked basis, matrix and witness comparisons. The independent binary representation, polynomial rank calculations and lattice constructions do not require trusting the certificate. Running and instrumenting the supplied programs was a separate software test.

All audit-created perturbations and reseals used copies under `/tmp/audit_spin3_hom/`. On the first required replay I left the runner's own three automatic temporary-directory tests at Python's default temporary location. I repeated the replay with TMPDIR explicitly set to the audit directory, as for the fresh experiments. The runner uses self-cleaning temporary directories. I removed the entire audit directory and verified its absence before creating this report. No snapshot file was edited.

## Theorems 1–5 — representations and charts

### 1. Integral lift and sharp degree

Quaternion multiplication gives the linear map on imaginary vectors $X\mapsto qX\bar q$, with scale $s=|q|^2$. Composition multiplies quaternions in order. Substitution into a degree-$l$ harmonic is homogeneous of degree $2l$ in $q$, even, and preserves harmonicity since the Laplacian acquires the factor $s^2$. Each coefficient of a quaternion monomial lies in the integer Laplacian kernel. Its quotient lattice is torsion-free, so integer coordinates exist in every lattice basis. Direct substitution already proves degree $l$ polynomial dependence on the entries of $R$.

After complexification, restriction to the parametrized null conic identifies harmonics with binary forms. Its kernel would be divisible by the quadratic radius, impossible for a nonzero harmonic by Fischer decomposition. The dimensions match. In the two complex quaternion coordinates the mixed Laplacian on the generating power cancels by $su\,tv-sv\,tu=0$ where $s,t$ are formal variables. Thus each entry is harmonic in four real variables. Orthogonality of distinct spherical harmonic degrees proves sharpness for every nonzero entry on the sphere.

### 2. Rational orthogonality for every l

Write $W(l,i)=i!(2l-i)!$ for the binary monomial squared norm. The real weight pair for offset $m>0$ combines the $l-m,l+m$ monomials with conjugate coefficients and relative sign $(-1)^m$. Its two real axes have equal squared norm $2(l-m)!(l+m)!$, while the middle axis has squared norm $(l!)^2$. Rational weight normalizations change these ratios by squares. This gives the manuscript's classes.

For positive rational $b,c$, the form $b|u|^2+c|v|^2$ represents 1 over the rationals. Indeed adjoining $-t^2$ gives an indefinite five-variable form, isotropic over each p-adic completion by the local dimension bound for quadratic forms over the p-adics, and over the reals. Hasse–Minkowski gives a rational zero with $t\ne0$ by positivity. For a unit vector $(u,v)$, the perpendicular vector $(-c\bar v,b\bar u)$ has norm $bc$. Iteration leaves the product of the weight classes, exactly $(2^l\prod_{j=1}^l(2j-1)!)^2$ for the displayed representatives, by pairing consecutive factorials. The empty case is immediate. This proves existence of equal-norm rational axes. The common norm need not be one. Fischer covariance now gives $D^TD=s^{2l}I$.

### 3. Frame, Jacobian and explicit reconstruction

Euler differentiation gives $2lI$, and infinitesimal imaginary quaternions rotate by twice their parameter. The angular vector fields have cyclic commutators and squared sum $r^2\Delta-E(E+1)$ in three variables, hence Casimir $-l(l+1)$. Differentiating multiplication gives the four frame identities. An independent shortcut applies the four-dimensional Laplacian to $D^TD$. Entry harmonicity leaves twice the derivative Gram sum, and $\Delta |q|^{4l}=4l(4l+2)|q|^{4l-2}$. This proves the stated $4l(2l+1)$ including the origin by polynomial continuation for $l\ge1$. The trivial derivative vanishes separately.

I constructed a fresh rational real basis in the binary weight space by normalizing the square classes, using Gaussian norms on single planes and the preceding perpendicular construction on paired planes. I expanded the substituted binary monomials by two binomial sums. Independently I checked the supplied harmonic rows and lattice splitting, computed angular generators from Cartesian derivatives and reconstructed the matrices by a coefficient recurrence. With $v=(x,y,z)$, $n=2l$, $D=\sum_j w^{n-j}A_j(v)$, the real-direction derivative gives

$$
jA_j=2A_{j-1}(v\cdot J)+(n-j+2)|v|^2A_{j-2},\qquad A_0=I,\quad A_{-1}=0.
$$

All integral entries matched. I checked the Laplacian, orthogonality and derivative Gram polynomials coefficient by coefficient in both constructions, the four frame equations in the Cartesian reconstruction, and all 576 ordered Hurwitz-unit products per degree in the fresh basis.

| l | Weight classes | Supplied common squared norm | Integral terms | Supplied D denominator | Fresh D denominator | Jacobian coefficient |
|---|---|---:|---:|---:|---:|---:|
| 0 | empty | 1 | 1 | 1 | 1 | 0 |
| 1 | 1 | 1 | 24 | 1 | 1 | 12 |
| 2 | 3,3 | 12 | 178 | 3 | 3 | 40 |
| 3 | 6,15,10 | 60 | 836 | 75 | 30 | 84 |
| 4 | 10,5,70,35 | 6720 | 2883 | 35 | 875 | 144 |

The differing constant denominators illustrate basis dependence. The all-degree argument uses the proof above. The explicit computation stops at four.

### 4. Order of the pole

For $h=\tan(\theta/2)>0$, $t=(3-h^2)/(1+h^2)$ and $dt/dh=-8h/(1+h^2)^2$. Thus $d\theta/dt=-(1+h^2)/(4h)$. Its pole is simple in $h$, with magnitude asymptotic to $1/(2\sqrt{3-t})$ in trace coordinates. Along a signed Rodrigues line the angle is $2\arctan |h|$, with right and left slopes $2,-2$. The axis Jacobian is the tangent projector divided by radius. The cosine composite has derivative $1/2$. Neither chart defect affects the polynomial action.

I checked the trace derivative algebraically, the logarithm series after half-angle substitution through order 32, all 13 stored coefficients, and both Padé residuals $16/525,128/72765$ at orders 3 and 5. The recursion ratio $2n/(2n+1)$ gives the stated geometric tail bound. Both denominators decrease and remain positive up to $3/4$. The Cayley inverse and four diagonal identities passed on 2,058 integer quaternion representatives with nonzero real part. The principal chart excludes half-turns.

### 5. Couplings and norm classes

Each skew contraction of a spinor pair contributes the determinant $s$. With $k=a+b-L$, this gives $C(D_a\otimes D_b)=s^k D_L C$, extended to zero by polynomiality. Conjugation on real binary forms contributes $(-1)^k$, removed by $i^{-k}$. Multiplicity one gives a rational line and $CC^T=cI$. For any rational basis change between equal-norm frames, $T^TT=rI$ implies $r^{2l+1}=\det(T)^2$, so $r$ is a rational square. The scalar class survives both basis changes and rescaling of the intertwiner.

I generated the highest-weight vector $[12]^k u_1^{2a-k}u_2^{2b-k}$ and lowered it successively on the two factors. For input exponents $i,j$, I normalized signed squared coefficients with $W(a,i)W(b,j)$. I compared against the Racah alternating sum in binomial form with terms
$(-1)^t {k\choose t}{2a-k\choose i-t}{2b-k\choose j+t-k}$.
All **1,439** allowed entries agreed, including zeros. The highest-vector squared norm divided by $(2L)!$ gives the class independently since the middle-axis norms are squares and reciprocal classes coincide. All 65 stored scalar Grams agreed up to the predicted squares. I checked all three infinitesimal equations and direct finite equivariance at the four representatives $q=(2,-3,1,4),(0,1,0,0),(1,1,1,-1),0$. Connectedness plus homogeneity gives the full polynomial identity.

Exactly **12/65 ordered triples** admit a rational row-isometry. Nine have one input zero, counting $(0,0,0)$ once. The remaining three are $(1,4,3),(4,1,3),(4,4,0)$. The classes for 111, 112 and 223 are 2, 6 and 10. Here “isometry” means orthonormal rows, equivalently an isometric transpose.

## Theorems 6–11 — parity, point clouds and degree

### 6–7. Parity and repeated factors

The radial weight is even and each linear point factor changes sign. Pairing every proper rotation with its negative cancels an odd scalar in the Haar integral. A Gram entry, distance or even scalar agrees with its mirror. After centring, chirality amounts to disjoint compact proper-rotation/permutation orbits of the cloud and its negative. Approximate a continuous separator on their union by a polynomial, average over the compact group and take the odd part. Some odd homogeneous component is nonzero. Conversely such a component precludes any improper symmetry. Without this parity qualification even adding 1 to an odd invariant would break the proposed test on achiral inputs.

I computed trilinear contractions by expanding the single tensor
$[12]^{a+b-c}[13]^{a+c-b}[23]^{b+c-a}$, where $[ij]=u_i v_j-v_i u_j$. Pairing with the three forms multiplies each term by its three monomial factorial weights. Distributing the last derivatives contributes $\binom{2c}{a+c-b}$ in the bundle's normalization. This avoids chained transvectant calls. The four nine-variable kernels had 6, 18, 72 and 192 nonzero terms and exactly the printed constants $32,-18432,13271040,-89181388800$.

Swapping equal degrees reverses the odd bracket tensor. Identical channels give identical factors and one shell makes all channels proportional. This argument is for triples, as Theorem 9 illustrates. Degree zero forces equality of the other two. Starting with 1 forces consecutive larger distinct degrees and even sum. Starting with 2 gives 234 first. Of 16 admissible unordered odd triples of sum at most 13, the distinct ones are 234, 245, 256 and 346. I checked the antisymmetry coefficientwise for every repeated case in that range.

### 8–9. Exact witnesses and trade-off

I generated sign and cyclic orbits, counted symmetries using ordered spanning frames and their Gram data, and searched all smaller odd sums. For $s$ distinct squared radii the Vandermonde matrix on powers $0,\ldots,s-1$ spans all radial evaluations. Thus the finite channel search rules out all higher channel choices at the smaller sums. Each listed value reversed under inversion and seven additional rational reflections. All seven supplied proper rotations preserved the values. Their reduced matrix denominators in source order are 1, 25, 25, 49, 81, 81, 25.

| Cloud | Proper/improper | First triple | Channels | Signed real coefficient of i |
|---|---:|---:|---|---:|
| T1 | 1/0 | 111 | 1,2,3 | -14976000 |
| T2 | 2/0 | 122 | 1,0,1 | -4718592 |
| T3 | 4/0 | 223 | 0,1,0 | -2548039680000 |
| T4 | 4/0 | 234 | 0,0,0 | -57532697542656000 |
| T5 | 12/0 | 346 | 0,0,0 | -28646805215170599793459200000 |

Both controls gave zero throughout, with symmetry counts 12/12 and 4/4. Each mirror gap is twice the absolute value. The 111 witness needs three independent channel vectors. Two channels alone cannot give a nonzero alternating determinant.

Put $A=a^2,B=b^2,C=c^2,H=d^2$, $V=(A-B)(B-C)(C-A)$, $U=A^2+B^2+C^2$ and $P=AB+BC+CA$. My coefficient expansions gave

| Contraction | Polynomial |
|---|---|
| Four-point 234 | $-79906524364800\,abcV$ |
| Six-point 223 | $-2123366400\,abcH(H-A-B-C)(B-C)$ |
| Twelve-point 346 | $405992137403211448320000\,abcV(2U-6P)$ |
| Four-point 2223 | $-4892236185600\,abcV$ |

I used twice the binary Hessian determinant for the intermediate quartic in 2223. A zero coordinate puts the orbit in a plane and equal squared coordinates permit an improper signed exchange. Otherwise 234 certifies chirality. Through band 2 the dipole vanishes and the remaining moments are even. Through band 3 a triple must repeat a degree to have odd parity, hence vanishes on this shell. The Hessian construction attains band 3 at order four. This establishes both sides of the trade-off.

**Attribution check.** [Harris, Kamien and Lubensky, Molecular Chirality and Chiral Parameters, equations 10–18](https://arxiv.org/pdf/cond-mat/9901174#page=6) already give the four- and twelve-point families, 234, the $abcV$ law, 346 and the two-tensor 223 mechanism. Their equation 16 uses $U-4P$. My calculation supports the manuscript's $U-3P$ up to scale. For $(1,2,3)$ and $(1,2,4)$ the latter gives $-49,21$ and the former $-98,-63$, so normalization cannot explain the difference. The earlier simple-moment argument has a narrower domain than Theorem 10. This overlap warrants attribution and does not establish copied code. The bundle's [2026 chiral moments reference](https://arxiv.org/abs/2603.26793) and [separation bounds reference](https://arxiv.org/abs/2610.26612) also exist. The two documents use N0 and N1_prov consistently as categories and assign no result N2_prov. I did not infer priority from their short search.

### 10. Minimum degree — independent lower bounds and attempted counterexamples

**Conclusion.** The minimum degree of a nonzero symmetric rotation-invariant polynomial odd under inversion is **7** with a fixed origin and **9** with translation invariance. Both occur at four points. Neither statement promises one polynomial that detects every chiral cloud.

**Written proof.** In characteristic zero, a symmetrized monomial over distinct point indices is a product of power sums minus collision terms with fewer distinct indices. Induction proves generation. Each homogeneous single-point monomial space splits into harmonic degrees $d,d-2,\ldots$ multiplied by even radial powers. The corresponding moments span the power sums after a linear change of coordinates. Centring kills the ordinary dipole. Restriction to the centred subspace is injective on translation invariants, with inverse substitution of the centred coordinates. A homogeneous lift to the free generator algebra can be averaged over rotations without changing its image. This last step justifies passing to invariants through the quotient. Finite-point relations can only lower the free dimensions. Weight zero minus weight one counts trivial summands since every nontrivial integer spin contributes both. Thus the written argument works as a lower bound for all point counts.

**Independent polynomial calculation.** I used orbit sums of coordinate monomials indexed by multisets of nonzero exponent triples. The basis element is the permutation average, with empty slots padded by zeros. In the complexified spin-one weight coordinates $x,y,z$ of weights $1,0,-1$, restrict to weight zero and impose the raising equation
$\sum_i(x_i\partial_{y_i}+2y_i\partial_{z_i})p=0$.
Only trivial summands have weight-zero highest vectors. For translation invariance also impose the three equations $\sum_i\partial_{u_i}p=0$ for $u=x,y,z$. On each occupied slot $(a,b,c)$ the raising terms have coefficients $b,2c$ and increments $(1,-1,0),(0,1,-1)$. Translation lowers one exponent with its multiplicity. Sort the new slots and combine equal outputs. Fraction-free integer column elimination gives exact rational ranks. Complexification preserves these dimensions. No sampled point evaluations were used to infer ranks.

| Points | Degree | Weight-zero columns | Rotation rank | Rotation nullity | Stacked rank with translations | Stacked nullity |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 1 | 1 | 0 | 1 | 0 |
| 4 | 3 | 8 | 8 | 0 | 8 | 0 |
| 4 | 5 | 51 | 51 | 0 | 51 | 0 |
| 4 | 7 | 255 | 252 | 3 | 255 | 0 |
| 4 | 9 | 1037 | — | — | 1035 | 2 |
| 11 | 5 | 54 | 54 | 0 | 54 | 0 |
| 11 | 7 | 325 | 322 | 3 | 325 | 0 |
| 11 | 9 | 1789 | — | — | 1785 | 4 |

I also computed the permutation cycle index for each $n=1,\ldots,11$. For a permutation with cycle lengths $r$, multiply $(1-t^r z^{mr})^{-1}$ over cycles and $m=-1,0,1$, average with conjugacy-class weights, and extract weight zero minus one. Centring multiplies the series by $\prod_m(1-tz^m)$. Degree $d$ uses at most $d$ occupied slots, so $n=11$ is stable through 11. The resulting dimensions from degree 0 to 11 are

| Regime | Fixed origin | Centred |
|---|---|---|
| Four points | 1,0,2,0,7,0,20,3,52,19,123,63 | 1,0,1,0,3,0,6,0,11,2,18,3 |
| Stable / free | 1,0,2,0,7,0,23,3,77,32,261,181 | 1,0,1,0,3,0,8,0,22,4,62,22 |

**Direct counterexample search.** I also tried symmetrizing a determinant times dot products. Pairs of determinants reduce to Gram determinants. By inclusion-exclusion one can use unrestricted index sums for each pattern of labels. At degree 5 a single dot leaves a transposition symmetry among the three determinant slots, so the sign cancels. At centred degree 7 a label used only once sums to zero. The four dot endpoints must cover the three determinant labels, with no spare pair for another label. Multiplicities must be 2,1,1. A loop and an edge, or two edges sharing the doubled vertex, admit the same cancelling swap. Enumeration found 11 degree-5 patterns and six centred degree-7 patterns after the corresponding filters, all cancelled. Degrees 6 and 8 have even inversion parity. An inhomogeneous odd polynomial can only retain its lower odd homogeneous parts, already excluded in the respective searches.

**Attainment and scope.** Summing $\det(x,y,z)(y\cdot z)|z|^2$ over ordered point triples gives 3 on the four supplied uncentred points, hence $-55296$ in the 122 convention. The four vertices have distinct squared-distance profiles and span affinely. Centred 234 on T4 gives the table's nonzero degree-9 value. Centring is a linear rational substitution. The uncentred sum also gives 1 on $(1,0,0),(1,1,0),(0,0,1)$, an affinely planar achiral set. Thus four is an attainment size for both and the first possible size for intrinsic chirality. An origin-dependent nonzero pseudoscalar alone does not certify intrinsic chirality.

### 11. No universal finite band

One may choose strength at least $\max(2,B)$ to guarantee spanning by the isotropic second moment. Existence for every sufficiently large size, including odd sizes, is also guaranteed by [Bondarenko, Radchenko and Viazovska](https://arxiv.org/abs/1009.4407). Take two designs of unequal sizes, one odd. Outside coincidences, an improper symmetry would realize one of finitely many permutations. For a fixed permutation, Gram preservation and oriented-volume reversal are closed analytic equations. If their union were dense, one set would have interior and its equations would hold identically on the connected rotation parameter space. Cross-block inner products vary, within-block ones are constant, hence the unequal blocks are separately preserved. Spanning makes the two conjugated block actions unique. Varying either rotation forces a central orthogonal action, necessarily $-I$ for negative determinant. This contradicts the odd block size. All radial moments on the unit sphere reduce to the same angular data.

For T5 the exact sum is zero, the second-moment matrix is $56I$, and every squared radius is 14. Rescaling to the unit sphere gives $4I$ and leaves the 12 proper and zero improper symmetries unchanged. This is an explicit **B=2** example. The argument for arbitrary B is by existence.

## Theorems 12–15 — binary homology

### 12. Two certificate types and independent code reconstruction

I used checkerboard interior squares plus alternate boundary dimers for the rotated surface patch, periodic directed edges with incident stars and unit squares for the torus, and nonnegative barycentric triples summing to $3(d-1)/2$ for the colour patch. In the latter, $x-y=1\bmod 3$ selects check centres, the remaining sites are qubits, distance two in the integer one-norm gives incidence and $-z\bmod 3$ gives colour. The reconstructed support sets agree with the certificate. I used row and column strings, the all-qubit word and the two periodic directions as independent logical representatives, respectively, and checked the supplied logical pairings too.

The orthogonal complement of $\ker H_Z$ is the row space of $H_Z$. The quotient pairing is therefore perfect after factoring both stabilizer spaces. For equal syndromes $z=e_1+e_2$ is a cycle. The joint kernel of $H_Z,L_Z$ contains the X boundaries and has exactly their dimension because the logical pairing is the identity. A zero pairing gives a boundary decomposition, while a nonzero bit selects an obstructing row. These types are mutually exclusive. For the torus, adding the relation among all stars gives a second coefficient vector for the same boundary. A logical obstruction can likewise have multiple nonzero bits.

I verified orthogonality, joint ranks and the two witness alternatives, including every stored witness triple. Both chain orientations gave the same distances and minimum counts. I enumerated nonzero logical cosets by Gray-code traversal of independent stabilizers, including $2^{24}$ words per orientation on the largest surface patch.

| Code | n | rank X | rank Z | k | Distance | Minimum chains per orientation, all nonzero classes combined |
|---|---:|---:|---:|---:|---:|---:|
| Surface 3 | 9 | 4 | 4 | 1 | 3 | 8 |
| Surface 5 | 25 | 12 | 12 | 1 | 5 | 52 |
| Surface 7 | 49 | 24 | 24 | 1 | 7 | 296 |
| Colour 3 | 7 | 3 | 3 | 1 | 3 | 7 |
| Colour 5 | 19 | 9 | 9 | 1 | 5 | 36 |
| Colour 7 | 37 | 18 | 18 | 1 | 7 | 140 |
| Torus 3 by 3 | 18 | 8 | 8 | 2 | 3 | 6 |

I checked 16,384 and 2,048 ordered equal-syndrome pairs per orientation at d=3 and all 8,192 and 1,024 cycles per orientation at d=5. The bundle's d=7 and toric structured counts are $(1+k)\sum_{j=0}^3\binom{n-r_Z}{j}$, giving 5,252, 2,320 and 528 trials. They need not be distinct. Its rank checks are exact for both orientations. Its surface distance search uses a parity double cover, where a closed walk switching sheets is a logical cycle and every odd cycle contains such a component. My 296 count is additional to the shipped table.

### 13. Restrictions

I rebuilt each coloured triangle by completing missing neighbours with outer vertices. I checked connectedness, triangle uniqueness, one or two incident triangles per edge, the three boundary edges, and connected links that are cycles inside and paths at the boundary. Together with Euler characteristic 1 this verifies a triangulated disc. The disc counts $(V,E,T)$ were $(6,12,7),(12,30,19),(21,57,37)$. I built each restricted boundary from the opposite links and the retained interior endpoints. All nine maps and both boundary matrices matched. On each triangle the retained endpoints give the first commuting square. A deleted-colour star maps to its link and every other interior star cancels in pairs. I checked both squares on all generators and that the projected logical word increases the boundary rank by one.

**General proof supplement.** In a properly three-coloured triangulated disc with triangular boundary, extend any interior star relation by zero coefficients on the three outer vertices. Each triangle has vertex sum zero. Adjacent triangles force equality of the coefficients on opposite vertices of their common edge. In the connected dual graph the coefficient for each colour therefore propagates unchanged, hence is zero from the boundary. The interior stars are independent and self-orthogonal by even links and paired interior edges. Euler and incidence give $T=2F+1$ for $F$ interior vertices, so source homology has dimension one.

For a deleted colour $c$, the graph of retained edges with outer endpoints temporarily restored is connected. Moving across an adjacent triangle leaves the retained edge unchanged or shares a retained vertex. Hence the interior incidence rows are independent after deleting the outer rows. A relation on the $c$ links gives equal coefficients on opposite $c$ vertices across each retained interior edge and zero at the outer $c$ vertex. The same propagation proves independence. There are $(T+1)/2=F+1$ retained edges and $F$ independent boundary and coboundary rows together in the dimension formula. Target homology has dimension one. The all-triangles word is a cycle and maps to the lone retained outer edge. The all-edges cochain kills each even link and evaluates to one there. This proves the induced isomorphism directly, independent of the finite tables.

### 14. Matching conditions

The three maps together are the triangle boundary in the disc. Its kernel vanishes and its image is the even-degree edge space including the three outer vertices. For a pair with common colour $a$, vanishing forces constancy on each $a$ star, with zero on the outer star. The interior stars have disjoint supports. Comparing degrees at every common-colour vertex gives independent disjoint nonempty constraints. Zero compositions and the ranks below establish both exact sequences for all choices of colour.

| d | Three-map rank | Full incidence rank | Two-map kernel dimension | Two-map rank | Comparison rank |
|---|---:|---:|---:|---:|---:|
| 3 | 7 | 5 | 1 | 6 | 2 |
| 5 | 19 | 11 | 3 | 16 | 4 |
| 7 | 37 | 20 | 6 | 31 | 7 |

### 15. Explicit failure of distance preservation

In the certificate's sorted edge order the outer edge is the last bit. Both endpoints have been deleted from the syndrome matrix. For each colour I verified zero syndrome and a one-rank increase on adjoining that bit to the boundary rows. I exhaustively minimized the weight among cochains annihilating every link and pairing to one with that bit. Since homology has dimension one this is exactly the nontrivial cocycle class.

| d | Edges, rank d1, rank d2 | Corner qubit indices for colours 0,1,2 | Cycle mask, all colours | Minimum cocycle masks in colour order | Minimum cocycle weight |
|---|---|---|---:|---|---:|
| 3 | 4,2,1 | 4,0,6 | 8 | 9,9,9 | 2 |
| 5 | 10,6,3 | 14,0,18 | 512 | 517,524,546 | 3 |
| 7 | 19,12,6 | 30,0,36 | 262144 | 262277,262692,270466 | 4 |

Indices are zero-based, masks decimal and bit 0 least significant. Each cycle mask has weight **one**. The single corner qubit need not be a source cycle. The all-qubit source cycle projects to the same outer edge by pair cancellation. A single restriction preserves the homology test and loses distance. The cocycle formula $(d+1)/2$ is verified only at these three distances.

## Verifier and resealing experiments

I tested 19 isolated changes. Each copy started with the shipped receipt and manifest. I ran the standalone verifier, then R4 with the original seal, then R4 in write mode with two jobs. Each check leaves the inputs untouched before the write. A pass below means exit 0, a failure exit 1. Grouped rows give the outcome of each individual edit.

| File and single change | Copies | Verifier | Original --check | Fresh --write |
|---|---:|---|---|---|
| Manuscript theorem 10 lower bounds 7 to 5 and 9 to 7, separately | 2 | Pass | Fail | Pass |
| Study theorem 10 summary, same two changes separately | 2 | Pass | Fail | Pass |
| First Jacobian formula in each document, $4l(2l+1)$ to $4l(2l+2)$ | 2 | Pass | Fail | Pass |
| Theorem 15 cycle weight 1 to 3 in each document | 2 | Pass | Fail | Pass |
| Manuscript T5 prose, 12 points to 13 | 1 | Pass | Fail | Pass |
| Tagged rational-isometry count 12 to 13, separately in Appendix A and study report | 2 | Fail | Fail | Fail |
| Verifier, replace the Jacobian leading factor 4 by 8 | 1 | Fail | Fail | Fail |
| Verifier, add one to $n-r_X-r_Z$ | 1 | Fail | Fail | Fail |
| Verifier, change the expected uncentred minimum 7 to 5 | 1 | Fail | Fail | Fail |
| Verifier, filter the odd-degree search by the expected lower bound in advance | 1 | Pass | Fail | Pass |
| Verifier, replace the first-odd comparison by equality with itself | 1 | Pass | Fail | Pass |
| Certificate, uncentred value -55296 to -55295 | 1 | Fail | Fail | Fail |
| Certificate, d=7 cosystole 4 to 5 | 1 | Fail | Fail | Fail |
| Certificate, one space after opening brace | 1 | Pass | Fail | Fail |

**All 19 edits failed against the original seal. Eleven passed fresh writes.** For the surviving changes the original receipt could still compare equal while the checksum comparison failed. I reran the newly sealed manuscript 7-to-5 copy and the self-comparison copy. Both passed a subsequent check with identical receipts and sums. The coupling count is keyed in both texts, so I distinguished it from a genuinely unkeyed 12. The two source survivors weaken a guard while leaving the baseline numbers correct. The stored dimension arrays, witnesses and other checks still supply independent constraints on those particular edits.

The standalone canonical test at verifier lines 2224–2227 compares parsed and reserialized data with regenerated data. Whitespace survives it. The runner's separate emit comparison at lines 165–168 rejects the changed bytes. The two numeric changes failed first at the minimum-degree and systole checks. A failed write still creates internally consistent hashes of a FAIL receipt. I verified 7/7 checksum success on the failed study-count copy. Consumers must require a successful status and a trusted original manifest.

**Mutation routing.** The driver tracks section reads through memoized dependencies and uses function-entry monitoring on isolated checks for source changes. It preloads baseline facts, selects only affected checks and runs only the document check on text edits. Coverage is counted from assignments. As a control I disabled all three filters on a copy, supplied no baseline facts and ran the full ordered verifier from the first check to first failure for every mutation. The resulting JSON was byte-identical to the receipt's mutation output hash, SHA-256 a928d2f63e003707c14ed6882179ef9ea2a8ee4ab954534c6454f2b8cea7cbf0. No skipped earlier failure was observed for the 137 shipped cases. This does not prove dependency completeness for future edits, especially changes to loading, output, shared state or fact production.

**Hardcoding and errors.** The degree cutoff, search boxes, generator denominator, ladder, distance targets, first odd degrees, expected check count 38 and mutation floor 80 are explicit. The verifier checks denominator clearing, computes dimensions and distances separately, tests the first surviving triple, derives norms and compares regenerated data. The nominal distance field in emit is copied from the target table. The separate distance routine is essential. Some printed facts such as the Jacobian factor, composite limit and systole are written directly after related tests. Neither emit nor the ledger is an independent oracle. The full derivative Gram is tested at three points in the bundle alongside a symbolic frame proof. The supplied code checks four coupling identities directly as polynomials and all 65 infinitesimally and at points. Its completeness sum covers input degrees through two. The manuscript's all-degree existence and design arguments remain written proofs.

The verifier distinguishes failed conditions from reported exceptions and stops at the first failure. I found no silent conversion of an exception into a mathematical pass. The driver's early-baseline error and the runner's discarded diagnostics are reproducible limitations. The rigorous result supported by replay is agreement with the supplied reference and the tested mathematical conditions. A replacement seal authenticates neither authorship nor the meaning of free prose.
