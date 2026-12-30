VERDICT: PASS_WITH_FIXES

# Independent audit of higher-distance and qutrit QEC certificates

**30 December 2026.** All **23/23 mathematical exclusions pass** at the stated parameters. This includes impure and nonadditive codes for \(K>1\). For \(K=1\) the statements use the usual **pure state** convention. All three SDP exclusions separate the specified LP with shadows. I found no contradiction with a known construction. I would withhold the original release's priority claims and its claim of complete verification until the fixes below are applied.

Audited snapshot `qec_higher_distance_blinded_r1`. SHA-256 of its original `SHA256SUMS`

`362fee72788e812b6d65a6957e2728a1445beb77eddbfdd198e4809b0a9ef41f`

| Check | Independent finding |
|---|---|
| Files | 59/59 listed files matched, no unlisted files apart from the manifest |
| LP | 20/20 contradictions, each with constant −1 and maximum remaining coefficient 0 |
| SDP | 3/3 exact identities, 81/81 positive definite dual blocks, 326 positive pivots, 283 reduced coordinate tests including the three constants |
| LP feasibility | 3/3 attached SDP witnesses and 19/19 applicable LP lower neighbors |
| Explicit codes | 10/10 supplied controls, two more stabilizers, RHSS and a rationally rotated RHSS projector |
| Exact binary primal checks | 149/149 G1 blocks PSD, 60/60 grouped row sums, 596/596 PSD including G2–G4 |
| Candidate mutations | 301/301 killed in each original run |
| New CLI probes | Original rejected 19/35. Hardened copy rejected 35/35 |
| Novelty | Supplied N0/N1/N2 = 21/2/0. Recommended **23/0/0** under the conservative default |

## Release findings

**B1. Withdraw the two “first exact” claims.** [Anglès Munné and Huber, arXiv:2603.19901, §§4.1–4.2 and Table 4.1](https://arxiv.org/pdf/2603.19901#page=9) already supply exact algebraic certificates for the two cases. I independently verified their published coefficients with rational arithmetic below. The candidate's rational-only format, small verifier and attached LP points remain useful. Priority for that narrower implementation is unestablished. Update the tags, notes, ledger, report and generator together. Binary \(n=11,d=3\) has a published upper bound of 42 in the same table. Its historical LP threshold 53 is still valid.

**B2. Bind the package and the conclusions.** The original CLI returns success after a certificate is deleted, after all controls are removed, or with a false rank-one implication, a swapped ID, a resealed N2 tag, or no witness for the seven-qubit separation. A forged manifest is invisible to this CLI. An external `sha256sum -c` and an independently trusted manifest hash catch file changes. Recomputing a payload's own digest alone cannot authenticate its meaning. The patch checks the release inventory, portfolio, controls, filename, corollary, tags and all three witnesses. It retains separate mathematical checks before the final inventory test.

**B3. Reject ambiguous or out-of-scope inputs.** A duplicate claim can preserve even the original payload digest. Bare `NaN` and `Infinity` in ignored fields, Boolean block indices and a JSON object in place of a matrix row can pass. The patched release uses a strict shared loader, rejects duplicate keys, restricts shapes and types, requires exactly one G1 block per index and checks the declared family. This is a format and trust issue. No accepted probe supplied an invalid mathematical proof of the parsed target.

**B4. Qualify the negative SDP scan.** The three LP vectors in report §1 pass exactly. LP feasibility, numerical failure to separate and a failed rounding attempt cannot prove primal SDP feasibility. With trace-normalized PSD dual variables even the assertion that a feasible primal forces optimum exactly zero needs a separate argument. The patch records inconclusive scans. I do not claim exact SDP feasibility at those three points.

**N1. Reproduction details.** Both original stdout hashes in §5 are stale. The referenced `R4_PARITY.json`, `scan1.log` and `solver/scanCtrl.log` are absent. The archived verifiers and certificates suffice for the positive results. The claimed elapsed times are machine-dependent.

**N2. Citation details.** In [MNH v2](https://arxiv.org/pdf/2408.10323#page=34), Theorem 22 is Eq. **141**. Eq. 150 is an appendix SDP template. Huber–Grassl's qutrit families are in Table **2**. The master table also interchanges the author lists of the length-nine and length-ten nonadditive constructions.

**N3. Scope of the self-tests.** Counting dimensions alone cannot verify the block transform. The G4 sign probe survives the original symmetry checks because it changes a symmetric unused map. The candidate's mutation battery sometimes counts exceptions as detections and uses only the smaller controls for kernel tests. Its 301/301 count is reproducible but gives no completeness guarantee.

## Independent reconstruction

`independent_audit_qec_hd.py` uses the standard library only. Its default proof reads data, hashes the package and performs a static syntax audit. It never imports or executes candidate or solver code. The optional adversarial phase executes disposable CLI copies in subprocesses. A temporary output probe serializes candidate coefficients for comparison **after** the independent proof succeeds. No values from that probe enter the proof. All mathematical calculations use integers or `Fraction`. The independent PSD test clears a common denominator and uses symmetric fraction-free Bareiss elimination, checking exact divisibility and every zero pivot's full remaining row.

### 1. Enumerators, distance and shadow

Put \(D=q^n,\ \rho=P/K\). Use the Hermitian Pauli basis for qubits and \(X^a Z^b\) over \(\mathbb F_3\) for qutrits, with \(\operatorname{Tr}(E^\dagger F)=D\delta_{EF}\). Define
\[
 A_i=\sum_{\mathrm{wt}F=i}|\operatorname{Tr}(\rho F)|^2,\qquad
 B_j=K^{-1}\sum_{\mathrm{wt}E=j}\operatorname{Tr}(EPE^\dagger P).
\]
Both constants are 1. For each \(E\) the summand of \(B-A\) is
\[
 K^{-1}\|PEP-\operatorname{Tr}(\rho E)P\|_{\mathrm{HS}}^2 .
\]
Thus \(B_j\ge A_j\ge0\), with equality in the first comparison below distance \(d\) by Knill–Laflamme. Rank one gives equality at *all* weights by scalar compression. For a rank-one distance-\(d\) **pure** code the traceless expectations of weights \(1,\ldots,d-1\) vanish, equivalently every such marginal is maximally mixed. This supplies `PU`. It does not follow from scalar compression alone. For example a product state satisfies all rank-one scalar compressions and has nonzero one-body expectations. A larger code passes scalar compression to every subspace by sandwiching with its projector. This proves the monotone upper bound at excluded \(K_0\ge2\). No corresponding inference from \(K_0=1\) is used.

Expand \(P=D^{-1}\sum_F\operatorname{Tr}(F^\dagger P)F\). Conjugation by \(E\) multiplies \(F\) by a character. On a site the sum of that character over nonidentity letters is \(q^2-1\) if the local \(F\) is identity and \(-1\) otherwise, by orthogonality of the nontrivial character. Therefore
\[
 K_j(i)=[z^j](1+(q^2-1)z)^{n-i}(1-z)^i,\qquad
 B_j=\frac K D\sum_i K_j(i)A_i .
\]
The exact signed row is \(K K_j(i)-D\delta_{ij}\). It is an equality for \(j<d\) (including `KL0`, which fixes \(\sum A_i=D/K\)), an equality `PS` at all remaining weights for \(K=1\), and a nonnegative `BA` row otherwise.

For the shadow, local orthogonality gives \(S=\mathrm{SWAP}=q^{-1}\sum_E E\otimes E^\dagger\). Let \(x\) mark \((I-S)/2\) and \(y\) mark \((I+S)/2\). Every coefficient in the trace of the tensor product of the marked projectors against \(\rho\otimes\rho\) is nonnegative. The letter coefficients are \(((q-1)x+(q+1)y)/(2q)\) at identity and \((y-x)/(2q)\) elsewhere. Multiplying by \((2q)^n\) gives
\[
 R_j(i)=[x^{n-j}y^j]((q-1)x+(q+1)y)^{n-i}(y-x)^i,\qquad
 \sum_i R_j(i)A_i\ge0 .
\]
In particular \(R_0(i)=(-1)^i(q-1)^{n-i}\), including the ternary factor \(2^{n-i}\). For \(P\otimes P\) the trace also has the positive factor \(K^2\). This proof uses neither stabilizer structure nor purity. Compare [Rains, Quantum shadow enumerators, Thms. 8 and 10](https://arxiv.org/pdf/quant-ph/9611001) and [Nonbinary quantum codes, Thm. 2](https://arxiv.org/pdf/quant-ph/9703048#page=3).

The audit multiplies local polynomials, checks the Krawtchouk involution and reconstructs each signed combination. Equality multipliers are free. Every used inequality multiplier is positive, with omitted ones zero. Each reconstructed vector agrees with the file and has \(c_0=-1,\ c_{i>0}\le0\), contradicting nonnegativity at \(A_0=1\). An independent rational phase-I simplex also produced the 19 lower-neighbor points in `independent.log`. Failure of a mutant certificate would not itself prove feasibility.

### 2. Pauli moments and the exact row sum

For binary labels write \(a+b\) for bitwise symplectic addition, \(s_a=\operatorname{Tr}(\rho\sigma_a)\in\mathbb R\), and \(\sigma_a\sigma_b=w_{ab}\sigma_{a+b}\). Then
\[
 H_{ab}=\operatorname{Tr}(\rho\sigma_a\sigma_b)=w_{ab}s_{a+b},\qquad
 \Gamma=\operatorname{Re}\big(\operatorname{diag}(s)H\operatorname{diag}(s)\big).
\]
\(H\) is the Gram matrix of the operators \(\sigma_a\sqrt\rho\) for the Hilbert–Schmidt product. Real parts preserve the PSD quadratic form on real vectors, so G1 is PSD. There is no factor two in taking the real part. With \(N=2^n/K\), Pauli completeness and \(\rho^2=\rho/K\) give
\[
 \sum_b\Gamma_{ab}
 =s_a\operatorname{Re}\operatorname{Tr}\!\left(\rho\sigma_a\sum_b s_b\sigma_b\right)
 =2^n s_a\operatorname{Tr}(\sigma_a\rho^2)=N s_a^2 .
\]
The same identity holds when grouping by the product label. Indeed, if the pair anticommutes its entry is zero. Otherwise \(w_{ab}=\pm1\) and \(\sigma_a\sigma_b\sigma_{a+b}=w_{ab}I\). All permutations of the three commuting labels preserve that sign and product. Swapping \(a\) with \(a+b\) is a bijection of ordered pairs.

Permuting sites and the three nonzero letters independently at each site acts by simultaneous row and column permutations. Averaging preserves PSD. For weights \(i,j\), overlap \(t\) and equal nonzero count \(p\), the five site counts are \(n-i-j+t,i-t,j-t,p,t-p\). They specify the entire orbit. Write \(h=t-p,\ \ell=i+j-t-p\). There are
\[
 \gamma_{ij}^{tp}=\binom ni3^i\binom it\binom tp2^{t-p}
                              \binom{n-i}{j-t}3^{j-t}
\]
ordered pairs. The orbit variable \(x_{ij}^{tp}\) is the **mean**, with zero for odd \(h\). For even \(h\), any permutation of the three weights \((i,j,\ell)\) at fixed \(h\) preserves the mean by the preceding bijections. The audit instead sorts the three counts \((i-t,j-t,p)\) and keeps \(h\), an equivalent key. This checks the entire symmetry reduction, including possible repeated weights, without dividing a second time by permutation multiplicities.

Since \(\Gamma_{a0}=\Gamma_{aa}=s_a^2\), one has \(A_i=\binom ni3^i x_{i0}^{00}\). The exact homogeneous row is
\[
 \mathrm{RS}_k=\sum_{i+j-t-p=k}\gamma_{ij}^{tp}x_{ij}^{tp}
                   -N\binom nk3^k x_{k0}^{00}=0 .
\]
The implementation groups by the first word and separately verifies equality with the product grouping as formal linear forms. This proves the constraints used in [MNH, Thm. 22](https://arxiv.org/pdf/2408.10323#page=34) directly from a projector.

For an extra check, \(H-ss^T\succeq0\) by projection away from the unit Gram vector at label zero. Operator-basis completeness gives \(H^2=NH\), since the Gram synthesis map on the full operator space has frame operator \(X\mapsto 2^nX\rho\). Thus \(NI-H\succeq0\). The real parts of the Schur products of \(H\) or \(NI-H\) with \(ss^T\) or \(\overline{H-ss^T}\) give precisely G1–G4. In particular G2 has entries \(s_{a+b}^2-\Gamma_{ab}\), G3 is \(N\operatorname{diag}(s^2)-\Gamma\), and G4 is \(NI-N\operatorname{diag}(s^2)-(s_{a+b}^2)_{ab}+\Gamma\). Only G1 enters these three proofs.

### 3. GST compression derived without a block-diagonalization assumption

Use the orbital matrices of \(H(n,4)\) fixing zero, as in [Gijswijt, Schrijver and Tanaka (2006)](https://doi.org/10.1016/j.jcta.2006.03.010) and [MNH Eqs. 85–86](https://arxiv.org/pdf/2408.10323#page=24). Necessity of the actual PSD blocks has a short tensor proof. It avoids any assumption about the completeness of a representation-theoretic decomposition.

In a single copy of \(\mathbb R^4\) put \(e=e_0,\ u=(e_1+e_2+e_3)/3,\ v=(e_1-e_2)/\sqrt6\). For each \(a\ge0,\ r\ge0,\ a+2r\le n\), put \(k=a+r,\ m=n-a\). Form the polynomial vector
\[
 f(U)=(Uv)^{\otimes a}\otimes
 \left(U(e\otimes u-u\otimes e)/\sqrt2\right)^{\otimes r}
 \otimes(e+Uu)^{\otimes(n-a-2r)}.
\]
Its coefficient \(f_i\) has weight \(i=k,\ldots,n-r\). Thus the compression \((f_i^T\widetilde\Gamma f_j)\) is PSD and has size \(n+a-2k+1\). This argument works for every positive matrix before imposing any code-specific equalities.

Mark each overlap by \(T\) and each equal nonzero letter by \(L\). In the sum of \(f(U)_x f(V)_y\) over ordered word pairs, the free site contributes \(1+U+V+UVT(2+L)/3\). The contrast contributes \(UVT(L-1)/3\) because its coordinate sum vanishes and its squared norm is \(1/3\). The alternating pair contributes \(UV(T(2+L)/3-1)\) from the two diagonal and two cross terms. The factors of two cancel against the pair normalization. Multiply these three factors to powers \(n-a-2r,a,r\) respectively. The coefficient of \(U^iV^jT^tL^p\) is exactly the orbital matrix element in the compression. All radicals have disappeared.

Specifically put \(I=i-a,\ J=j-a,\ s=t-a\), and define
\[
 \beta^{m,s}_{I,J,r}=[U^I V^J W^s]\{UV(W-1)\}^r
                      (1+U+V+UVW)^{m-2r}.
\]
On substituting \(W=1+z\), the coefficient at \(U^I V^J z^b\) becomes
\(\binom{m-2r}{b-r}\binom{m-r-b}{I-b}\binom{m-r-b}{J-b}\),
zero outside the valid domain. Expanding \((W-1)^b\) recovers the alternating GST sum with sign \((-1)^{b-s}\binom bs\). The compression coefficient for \(t\ge a\) is
\[
 \alpha_{\rm audit}=3^{-t}\beta^{n-a,t-a}_{i-a,j-a,k-a}
                 [L^p](L-1)^a(2+L)^{t-a}.
\]
It vanishes for \(t<a\). Thus each term selecting \(g\) powers of \(L\) from the contrasts has sign \((-1)^{a-g}\) and power \(2^{t-a-p+g}\). Compared with MNH, the entire block has the positive diagonal congruence \(D_i=3^{-i/2}\) on both sides. **The apparent missing \(3^{(i+j)/2}\) is intentional and harmless.** These are exactly the rational matrices paired with the submitted duals.

The script contracts local tensors over integer coordinates, restores norm factors rationally and checks every coefficient against the Boolean polynomial and the binomial moments. It independently builds \(\gamma\) by counting the 16 possible local letter pairs and convolving. At fixed ordered \((i,j)\) it also checks the full weighted orthogonality identity, for all feasible orbit labels \(v,w\) at those weights,
\[
 \sum_{a,k}\frac{\mu_{a,r}\alpha_v\alpha_w}{h_i h_j}
     =\delta_{vw}\gamma_v,\quad
 h_i=\binom{n-a-2r}{i-k}3^{-i},\quad
 \mu_{a,r}=\binom na2^a\left(\binom{n-a}r-\binom{n-a}{r-1}\right).
\]
Only blocks containing both weights contribute. Here \(h_i=\|f_i\|^2\). The checks include \(\sum_b\mu_b\dim b=4^n\) and \(\sum_b(\dim b)^2=\binom{n+4}{4}\). The direct compressions already suffice for weak duality.

| \(n\) | Sizes in ascending order, with multiplicities of distinct blocks | Blocks | \(\sum \mathrm{size}^2\) | Ordered α/β slots incl. zeros | G1–G4 entry maps |
|---|---|---:|---:|---:|---:|
| 7 | 1×4, 2×4, 3×3, 4×3, 5×2, 6×2, 7×1, 8×1 | 20 | 330 | 2,389 | 1,320 |
| 8 | 1×5, 2×4, 3×4, 4×3, 5×3, 6×2, 7×2, 8×1, 9×1 | 25 | 495 | 4,326 | 1,980 |
| 10 | 1×6, 2×5, 3×5, 4×4, 5×4, 6×3, 7×3, 8×2, 9×2, 10×1, 11×1 | 36 | 1,001 | 12,201 | 4,004 |

Each coefficient form equals its transpose entry as a dictionary of exact values. The optional external comparison agreed on all 1,826 orbit sizes, 18,916 α/β slots, 7,304 matrix entries and 112 scalar rows, including row senses. This includes the full pre-parity ordered orbit set for the structure constants.

### 4. Exact dual checks

For each rational symmetric \(Y\), multiply by the positive least common denominator. On a positive pivot \(p\) use the trailing matrix \((pB-vv^T)/p_{\rm previous}\), initially \(p_{\rm previous}=1\). This is a positive scaling of the Schur complement. A zero diagonal with any nonzero tail is indefinite by a two-by-two principal minor. Otherwise delete the zero row and column. Reject asymmetry, a negative pivot or an inexact division. This proof is independent of the candidate's rational LDL reconstruction.

The pairing adds each diagonal once and each lower off-diagonal **twice**. Every unlisted multiplier is zero. I checked all signs and the coefficient identity on the complete reduced coordinate set, with \(x_0=x_{00}^{00}=1\).

| Binary exclusion | G1 blocks | Positive pivots | Coordinates | Exact coefficient of \(x_0\) |
|---|---:|---:|---:|---:|
| ((7,1,4)) | 20 | 70 | 56 | \(-25818628519/70368744177664\) |
| ((8,9,3)) | 25 | 95 | 80 | \(-16432472773/633318697598976\) |
| ((10,5,4)) | 36 | 161 | 147 | \(-25016647/10995116277760\) |

All 280 nonconstant coefficients vanish exactly. Since \(\langle Y_b,M_b\rangle\ge0\) for PSD matrices, and all inequality weights have the required sign, the sum of these pairings and weighted scalar rows cannot equal the negative constant. There is no numerical tolerance, dual attainment or strict feasibility assumption.

The following exact \(A_0,\ldots,A_n\) passed normalization, nonnegativity and **every** LP row at the excluded parameters.

* ((7,1,4)) gives `(1,0,0,0,35,42,28,22)`, including `PU` and `PS`.
* ((8,9,3)) gives `(1,0,0,0,0,0,196/9,16/3,1/3)`.
* ((10,5,4)) gives `(1,0,0,0,0,0,54,48,63,16,114/5)`.

These show separation from the specified LP plus shadow inequalities. They make no claim about stronger LPs or about existence of projectors.

## Exact code experiments

I enumerated generator spans, checked symplectic commutation and exact group sizes, and counted the centralizer by dynamic programming over local syndromes and weight. This supplies an independent \(B\) before applying MacWilliams. All distances equal the advertised values. The qutrit controls were `[[3,1,2]]`, `[[4,2,2]]`, `[[4,0,3]]`, `[[5,1,3]]` and `[[5,3,2]]`. Their complete enumerators and the five binary controls are in `independent.log`. The degenerate binary length-six control has \(A_2=B_2=1\).

The additional binary stabilizer uses the [length-ten check supports](https://qecchallenge.com/codes/10-2-4.html). It has \(A=(1,0,0,0,0,0,90,0,135,0,30)\) and \(B_4=90\). For an extra qutrit check I found the graph stabilizer \([I_7\mid G]\) with row strings of \(G\)

`0222212 2000111 2000210 2000202 2122011 1110102 2102120`.

It is self-dual with \(A=B=(1,0,0,0,70,336,812,968)\). Thus the ternary length-seven distance-four upper bound 1 is attained under the pure-state convention.

For binary codes I multiplied actual signed Paulis with \(\sigma(x,z)=i^{|x\wedge z|}X^xZ^z\), retaining both phase bits. I checked \(P^2=P\) by convolution, using \(P=(K/2^n)\sum_a s_a\sigma_a\). I used the cyclic projector of [Rains, Hardin, Shor and Sloane, p. 1](https://arxiv.org/pdf/quant-ph/9703002#page=1) and a second projector obtained by local \(Z\)-axis rotations of cosine \(3/5\) and sine \(4/5\) on two sites. Both have trace 6, satisfy direct \(PEP=s_EP\) for every error below weight two and fail it at weight two. Six is not a power of two. The rotated case exercises noncommuting support and signed contributions.

For each projector I grouped the unaveraged contributions by actual ordered type, divided by the full orbit size including zero entries, verified equality of all orbit representatives related by triple permutations and checked both versions of the pointwise sum. Missing Pauli coefficients represent zeros. Odd mismatch gives a zero real moment before any merging. This bypasses the abandoned `solver/gtilde.py`. For a stabilizer the nonzero moment support is \(S\times S\), entirely commuting, with each entry 1. An odd mismatch on such a pair indicates incorrect input labels.

| Binary projector | Nonzero Pauli coefficients | G1 blocks | Sum of G1 ranks | Grouped RS |
|---|---:|---:|---:|---:|
| [[5,1,3]] | 16 | 12 | 4 | 6 |
| [[6,1,3]] | 32 | 16 | 25 | 7 |
| [[7,1,3]] | 64 | 20 | 47 | 8 |
| [[8,3,3]] | 32 | 25 | 20 | 9 |
| [[6,0,4]] | 64 | 16 | 5 | 7 |
| [[10,2,4]] | 256 | 36 | 43 | 11 |
| RHSS ((5,6,2)) | 22 | 12 | 12 | 6 |
| Rotated RHSS | 53 | 12 | 12 | 6 |

The rotated projector produced 1,052 ordered anticommuting pairs and 288 negative real contributions before averaging. Every applicable inequality held. I tested all 81 submitted dual blocks against matching-length primal blocks. Every pairing was nonnegative. For example, transferring the length-eight dual to the actual dimension-eight code breaks the target `KL0, RS0, RS6, RS8` equations. The length-ten transfer breaks `KL0, RS0, RS6, RS8, RS10`. At length seven even the distance and purity assumptions differ. At each code's own parameters the admissible weighted sums are nonnegative. This distinguishes the parameter-dependent scalar equalities from the reusable PSD maps.

## Verifier review and adversarial evidence

Line numbers refer to the **original** `verify_qec_higher_distance.py`. I reviewed the full file, then tested its CLI on isolated writable copies. No source edits touched the snapshot.

| Lines | Assessment |
|---|---|
| 1–41 | Standard library and explicit rejection work under optimization. Disabling the integer digit limit globally is unnecessary. Line 359 eagerly formats the whole successful pivot list, including intermediate integers longer than the default limit. Formatting only on failure resolves that problem. |
| 42–77 | Fraction parser rejects Boolean rationals, non-ASCII digits, decimal and exponent strings, and nonpositive denominators. Noncanonical but exact leading zeros are harmless. JSON loader misses duplicate keys and nonfinite constants. Gzip decompression was unbounded. Digest excludes its own field as expected. |
| 78–114 | LDL updates and reconstruction are exact for the parsed fractions. Zero-column and symmetry checks are sound. Validate all row lengths before transposed indexing to avoid an exception on ragged data. |
| 115–180 | Both polynomial signs, the lower summation limit on the shadow, integer types, KL0, rank-one rows and feasibility tests agree with the derivation. |
| 181–245 | Orbit domain, counts, support, β and α agree with the tensor calculation. The sorted weight triple and mismatch count suffice. |
| 246–303 | Confirmed parity deletion, diagonal cases, all four family maps, \(3^i\binom ni\) and product-weight RS normalization. Optional G2–G4 are outside the submitted proofs. |
| 304–340 | Numeric header fields and primary claim are checked. `implies`, ID, regime, filename and novelty semantics lack binding. Farkas signs and the complete recomputed vector are correct. |
| 341–397 | Checks membership and duplicates but permits Boolean indices, other block families, misleading `blocks_used` and iterable non-arrays. Omitting a zero block would be algebraically harmless. Full rectangular traversal correctly counts off-diagonals twice and rejects any nonconstant residual. |
| 398–422 | Supplied witnesses are evaluated at the exact target. Presence depends on a user-editable novelty tag, even though all three claim separation. |
| 423–488 | Rank, commutation, counts and distance formula are sound on the supplied prime-field inputs. Controls need strict type, digit, range and inventory checks. A distance lower bound suffices for feasibility. The independent code also checks equality. |
| 489–535 | Involution, shadow, counts, dimensions, LDL cases and symmetry help detect regressions. They cannot establish the tensor coefficients. The independent comparison covers these in full. |
| 536–605 | The AST test is syntactic. The control loader bypasses even `parse_float`. The CLI prints a portfolio hash without comparing it to a trusted value and succeeds on incomplete sets. Its control exclusion test also over-applies monotonicity to rank one, risking a false rejection. |

**Probe accounting.** Each row below counts distinct executions. Proof-content mutations were resealed unless the digest or raw JSON boundary was the subject of the test. The old CLI's results distinguish attacks on mathematics from attacks on presentation and packaging.

| Probes | Count | Original | Hardened |
|---|---:|---|---|
| Opposite skew changes of \(2^{-521}\) preserving the symmetric pairing, zero pivot with remote \(2^{-1024}\) tail, Schur pivot of \(-2^{-510}\), ragged last row | 4 | reject | reject |
| Swap RS7/RS8, preserve witness mass while swapping last two weights, lower \(K\) to the actual code dimension | 3 | reject | reject |
| Forged payload digest, negative denominator, decimal string, exponent string, quoted NaN, Boolean rational, Unicode digit, numeric float, floating control parameter | 9 | reject | reject |
| Wrong product-weight row, ternary SH0 sign, weight-six G1 sign | 3 | reject | reject |
| Boolean index, object in place of a one-element row, unannounced zero G4 block, false `blocks_used` | 4 | accept | reject |
| Omit N0 witness, false rank-one corollary, N2 promotion, swapped ID | 4 | accept | reject |
| Duplicate conflicting claim, bare NaN, bare Infinity | 3 | accept | reject |
| Delete a certificate, replace manifest, empty controls, out-of-field generator digit | 4 | accept | reject |
| Flip unused G4 sign | 1 | accept | reject by file integrity |

For a minimal reproduction, prepend a second `"claim"` key with a false string to the first LP object, keeping the actual claim last. Python's default decoder discards the earlier entry. The CLI accepts with the **same** portfolio digest. Separately, merely removing `A_q2_n4_K1_d3_lp.json` yields a successful 22-certificate run. The new suite records both cases. The \(K=8\) substitution failed on eight independent coordinates. The mass-preserving witness edit failed `KL1` by −180. The two kernel edits to product rows and G1 caused 73 and 10 nonzero residuals respectively. The ternary SH0 sign flip violated a control by −24.

## Prior art and classification

| Exclusions, grouped by method | Count | Evidence and recommendation |
|---|---:|---|
| Binary LP, \(d=3\), excluded \((n,K)=(4,1),(5,3),(6,3),(7,4),(8,10),(9,14),(10,25),(11,54)\) | 8 | N0. [MNH Example 11](https://arxiv.org/pdf/2408.10323) covers the pure four-qubit case. [Rigby–Olivier–Jarvis Table III](https://arxiv.org/pdf/1907.04537#page=8) gives the historical LP ceilings 2, 2, 3, 9, 13, 24, 53 at lengths 5–11. |
| Binary LP, \(d=4\), \((6,2),(7,2),(10,6),(11,8)\), and \(d=5\), \((12,3)\) | 5 | N0. The same table has upper ends 1, 1, 5, 7 and 2. Its binary \(d=4,n=7\) interval is 0–1. The separate pure-state exclusion resolves the endpoint. |
| Ternary LP, \(d=2\), \((3,4),(5,28)\), and \(d=3\), \((4,2),(5,4),(6,10)\) | 5 | N0. [Rains' Singleton theorem](https://arxiv.org/pdf/quant-ph/9703048#page=3) gives \(K\le q^{n-2d+2}\) for \(K>1\). |
| Ternary LP, \(d=4\), \((7,2),(9,16)\) | 2 | Conservative N0. The two bounds 1 and 15 beat Singleton 3 and 27. [Huber–Grassl, p. 13](https://arxiv.org/pdf/1907.07733#page=13) Table 2 concerns **QMDS** families at \(D=3\). Table 3 is \(D=4\). Table 2 rules out saturation at \(n+k=8,12\) with \(d=4\), not these smaller general dimensions. I found no verbatim theorem for both thresholds there, nor a basis to assert priority from absence. |
| Binary SDP ((7,1,4)) | 1 | N0. [Huber–Gühne–Siewert (2017)](https://arxiv.org/abs/1608.06228) exclude the seven-qubit AME state analytically. [MNH §9.1 and Appendix B](https://arxiv.org/pdf/2408.10323#page=35) also address it. |
| Binary SDP ((8,9,3)), ((10,5,4)) | 2 | Change both N1 to N0. [MNH Observation 25](https://arxiv.org/pdf/2408.10323#page=37) reports numerical residuals. The [2026 follow-up](https://arxiv.org/pdf/2603.19901#page=10) provides exact certificates for both. |

The [nine-qubit dimension-12 construction](https://arxiv.org/abs/0704.2122) and [ten-qubit dimension-24 construction](https://arxiv.org/abs/0709.1780) respect the binary distance-three ceilings 13 and 24. The explicit length-eight and length-ten stabilizers attain the two MNH bounds. No audited exclusion contradicts a construction found in the cited sources or the control search. This literature search cannot certify the absence of every unpublished construction or the first use of a particular serialization.

### Independent check of the priority conflict

The prior [general-code repository](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates) uses \(\mathbb Q(\sqrt3)\), with a [readout notebook](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/blob/main/General-readout.ipynb) that also prints floating diagnostics. The paper's proof uses exact algebraic arithmetic and rational sign bounds. It would be inaccurate to label their files pure rational matrices or their notebook entirely float-free. It is equally inaccurate to classify the prior evidence as only numerical.

`check_prior.py` tests the published [8_9_3 data](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/blob/main/cerf/general/8_9_3.jl) and [10_5_4 data](https://github.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/blob/main/cerf/general/10_5_4.jl), stored as coefficient pairs in `literature/`. The source blobs were `94b41bb69bb0a53d6eff458041582e962bb88913` and `ed6e6cf106aaa32a48371b354c2624e79863efc9`. I used their numbers only, without executing Julia code or loading pickles.

For each published \(Y_{ij}=u+vz\), first form \(z^{i+j}Y_{ij}\) with **absolute weight indices** and reduce \(z^2=3\). This is the dual congruence corresponding to the rational G1 normalization above. Evaluate each resulting affine entry at both
\[
 r_-=\lfloor\sqrt{3\cdot10^{60}}\rfloor/10^{30},\quad r_+=r_-+10^{-30}.
\]
Use \(-C_j/2^n\) on the audit's KL rows and eliminate the \(A_i\) coordinates with `RS1` through `RSn`. The RS pivot is \((2-N)\binom ni3^i\). This directly reconstructs the identity, so no auxiliary `w` is needed. Both endpoints gave full-rank positive blocks (95 and 161 pivots respectively), **constant −1 and exactly zero residual** for each target. The identity is affine and PSD is convex, so the original value \(z=\sqrt3\) lies between two verified feasible duals. This independently proves exactness of the earlier data and supplies a rational specialization. I derived the rational endpoints in this audit. The published data are algebraic.

## Replay, patch and evidence

I ran Python 3.14.8 with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. All six original executions under `-I -B`, `-I -O -B` and `-I -B -W error` exited 0, with **0 stderr bytes** and byte-identical stdout for each tool across modes. The verifier checked 23 proofs and 10 controls. The suite killed 263 semantic, 23 digest and 15 kernel mutants. Static inspection of both entry points found zero asserts, floating literals or direct float calls. The only true arithmetic divisions in those sources are verifier line 102 and mutator line 172, both using fractions. Exponents in the audited mathematical rows are nonnegative. Solver scripts are outside this claim. On altered data the original loader can instantiate nonfinite floats and the control path can receive ordinary floats, as the probes demonstrate.

| Output | SHA-256 |
|---|---|
| Original verifier stdout | `ca2729b8ef65662e005a63dcea769e5126c69ea9804cf698ec55b53803efcd59` |
| Original mutator stdout | `5c46e260a690f62f6349aecb6e945bb2973136297a2362afa6eece33622153bf` |
| Original portfolio | `3b39f7596ea817b1ab2d62c7bef0a793fca50637e2550097d3b7fc79450be1ad` |
| Independent default stdout, all three modes | `dc29edfdc37c478662f09e54ab57e0b852928effdf4940c85cfc4b1f2aada83f` |
| Hardened verifier stdout | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| Hardened mutator stdout | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |
| Hardened portfolio | `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6` |
| Tested hardened `SHA256SUMS` | `71233136607dfcc2a5d5dceb1bacfe79f54030db35c7edfa35f9669946a86e03` |

`candidate_hardening.patch` is a unified diff. A text diff cannot directly update compressed JSON. The included `refresh_release.py` performs the one-time metadata migration against the pinned original manifest and reseals the copy. `apply_copy.sh` already ran this sequence successfully to make `patched/`. The patch adjusts eight certificates' descriptive fields and digests, preserves every mathematical object, updates the generator and prose, and adds the missing N0 witness test. Patched verification and mutation runs passed all three modes with byte parity and empty stderr, including **302/302** mutant detections. The patched CLI is deliberately pinned to this release. Future legitimate releases require new pins. A local manifest remains a consistency check, and a trusted digest must be kept outside the distribution.

From the audit directory, the following commands reproduce the checks. The optional fresh-copy name must be unused.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
bash replay.sh
bash verify_audit.sh
python3 -I -B -W error independent_audit_qec_hd.py --attacks
bash apply_copy.sh fresh-copy
bash replay.sh "$PWD/fresh-copy" fresh-replay
python3 -I -B -W error independent_audit_qec_hd.py --patched fresh-copy
```

The recorded evidence is in `integrity.log`, `replay.log`, `replay/`, `independent.log`, `selfcheck.log`, `prior.log`, `attacks.log`, `patch_apply.log`, `replay_patched.log`, `replay_patched/` and `patched_attacks.log`. The separate prior-art check is included in `verify_audit.sh`. The original snapshot remained read-only throughout.
