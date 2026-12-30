# Blinded Hubbard audit at half filling

**Both stated rational bounds pass** for translation-invariant (TI) states on the infinite square lattice at $t=1$, $t'=0$, $U=8$ and mean density one. The tighter witness improves the floor by
$1444652998771971670407/1208925819614629174706176$, about $0.00119498895245$ per site.
Each certificate uses an exact SOS **plus a rigorous nonzero remainder allowance**. Dropping that allowance or moving the triplet dressing changes the certificate.

| Scope | Verdict | Finding |
|---|---|---|
| `cert_halffilled_u8.json.gz` (A) | **AUDIT_PASS** | Exact reconstruction and independent agreement with the packed Lean data |
| `cert_fF150.json.gz` (B) | **AUDIT_PASS** | Exact reconstruction from all 15 factors and 2,634 Ward rows. No corresponding formal theorem was staged |
| Lean statement and semantic bridge for A | **AUDIT_PASS_WITH_CAVEATS** | No gap found on static review. Python replay matches every checkpoint. Elaboration and kernel acceptance remain untested by design |

| Witness | Standard lower bound | PH lower bound | Standard decimal, approximate |
|---|---|---|---|
| A | $-41933872420224234341557/75557863725914323419136$ | $-193049599872052881179829/75557863725914323419136$ | $-0.554990180404505525$ |
| B | $-669497305724815777794505/1208925819614629174706176$ | $-3087348944954074127206857/1208925819614629174706176$ | $-0.553795191452054757$ |

**Claim provenance.** Both gzip payloads contain exactly `model, U, density, scale, mu, orbits, triplets, sectors, ward`. There is no embedded claim in either payload. The reported stale-field diagnosis is unsupported by these bytes. The earlier verifier's behavior and any external target it used remain unexamined. My verifier computes the fraction before comparing with the two external targets. It reads only the JSON inputs. The sector and projection conventions were recovered from the formal source for A and applied unchanged to B.

## 1. Hamiltonian, literature and independent ED

Let $N_0=n_{0\uparrow}+n_{0\downarrow}$. Expansion gives
$h_{\rm PH}=h_{\rm std}-4N_0+2I$. Thus $e_{\rm std}-e_{\rm PH}=+2$ at mean density one. The local operator difference $4N_0-2I$ takes values $-2,2,6$. It becomes a scalar after summing in the fixed half-filled sector, or in expectation. The two positive-axis bonds per site give four directed bilinears **per spin**, eight with spin resolved. Each undirected edge carries hopping $-1$ and its adjoint exactly once.

The cited identifier belongs to [Xizhi Han, *Quantum Many-body Bootstrap*, arXiv:2006.06002v2](https://arxiv.org/abs/2006.06002), a single-author 2020 SciPost submission. I could not substantiate the supplied “Han et al., PRX 2020” attribution. [Equation (5)](https://arxiv.org/pdf/2006.06002#page=3) uses ordered nearest-neighbor pairs and $U n_\uparrow n_\downarrow$, equivalent to the standard convention here. [Table 2, 2D at $n=1,U=8$](https://arxiv.org/pdf/2006.06002#page=5) gives $-0.565$ at $K=7$ and AFQMC $-0.5247(2)$. The latter is a numerical comparison. Neither value enters the proof.

`independent_ed_check.py` builds separate integer Fock matrices for each convention with $N_\uparrow=N_\downarrow=|\Lambda|/2$. Each hop uses the two occupation-parity signs. All entries satisfy $H_{\rm std}-H_{\rm PH}=2|\Lambda|I$. Signed rectangular reflections and spin exchange give a complete orthogonal basis, with every block checked for closure. Newton identities on exact traces give both sets of characteristic polynomials. For a real-spectrum block $B$, all coefficients of $\det(zI+bB-aI)$ are positive iff $\lambda_{\min}(B)>a/b$ for $b>0$. A nonpositive shifted eigenvalue would give a nonnegative root. Integer bisection gives the following per-site brackets $(l,u]$.

| Geometry | Bonds / unique | Dimension | Standard $(l,u]$ | PH $(l,u]$ |
|---|---:|---:|---|---|
| Open $2\times2$ | 4 / 4 | 36 | $(-0.33005873956799,-0.33005873956798]$ | $(-2.33005873956799,-2.33005873956798]$ |
| Open $2\times3$ | 7 / 7 | 400 | $(-0.36296559208174,-0.36296559208173]$ | $(-2.36296559208174,-2.36296559208173]$ |
| Periodic $2\times2$, simple graph | 4 / 4 | 36 | $(-0.33005873956799,-0.33005873956798]$ | $(-2.33005873956799,-2.33005873956798]$ |
| Periodic $2\times2$, positive-axis multigraph | 8 / 4 | 36 | $(-1.05137424173104,-1.05137424173103]$ | $(-3.05137424173104,-3.05137424173103]$ |

On a side of length two the two positive-axis translates connect the same pair. The doubled torus therefore has hopping magnitude two on the simple graph. Its much lower energy cannot be used as an open tiling bound.

**Tiling.** For any finite open tile with its internal lattice bonds and a fixed-number half-filled state, take the even CAR product over disjoint copies. Number conservation makes each one-fermion mean zero, hence every intertile hop has zero expectation. Translation averaging over a period, or taking a weak-* limit of box averages for a nonperiodic tiling, gives a TI state of density one with the tile energy per site. Boundary tiles contribute a vanishing fraction. Thus each open result is a variational upper bound. Both exceed both proposed floors. Section 3 gives a strict gap for every such tiling.

The same boundary argument applies to thermodynamic lower bounds. Extend fixed-number states on growing boxes by an even exterior state and average translates over the boxes. For a subsequence realizing the energy liminf, a limit point is TI, has density one, and has that energy density. Bounded finite-range boundary terms vanish per site. This step is mathematical context for the formal TI-state theorem.

## 2. CAR, the triplet and admissible symmetries

For $D=((i_\ell,j_\ell))_{\ell=1}^r$ use
$$
E(D)=\sum_{s_1,\dots,s_r}c^\dagger_{i_1s_1}\cdots c^\dagger_{i_rs_r}
 c_{j_rs_r}\cdots c_{j_1s_1}.
$$
Permuting whole pairs has two cancelling fermion signs. The adjoint reverses every pair. The charged seeds are $E(D)c_{is}$ and their full adjoints. In `triplets` the first pair is marked $(i,j)$, with the remaining pairs forming $D$. Define $T_{ab}=c^\dagger_{ia}E(D)c_{jb}$ and $X^k=\sum_{ab}\sigma^k_{ab}T_{ab}$.

**Ordering falsifier.** A literal left product $E(D)c_i^\dagger\sigma^k c_j$ in the question is generally different. For $D=[(u,v)]$ it adds $\delta_{vi} c_u^\dagger\sigma^k c_j$ to the displayed sandwiched operator. There are 16 affected seeds in each file. Expanding those corrections on both sides changes the density coefficient by $381958409896024294872000$ (A) and $259893581466683696890224$ (B) in Section 3 units. This breaks the recorded density cancellation. The passing verdicts use the sandwiched definition of `State.lean` lines 150–169.

For any complex vector $z$, the Gram quadratic form is
$\sum_k\omega((\sum_r z_r X_r^k)^\dagger(\sum_s z_s X_s^k))\ge0$ by positivity. This requires no invariance. Conjugating the first Pauli coefficient gives
$$
\sum_k\overline{\sigma^k_{ab}}\sigma^k_{cd}
=2\delta_{ac}\delta_{bd}-\delta_{ab}\delta_{cd}.
$$
Thus with $A=T_{01},B=T_{10},C=T_{00}-T_{11}$ the kernel is $2A_r^\dagger A_s+2B_r^\dagger B_s+C_r^\dagger C_s$. The $x$ and $y$ cross terms cancel because $X^x=A+B$ and $X^y=-iA+iB$. The $i\epsilon^{klm}\sigma^m$ in Pauli multiplication vanishes for $k=l$. Products with unequal components need not vanish in a state. The program checks all 36 multiplication entries and all 16 completeness entries with Gaussian integers. There is no factor of three from assuming equal components. Each dressing is a spin scalar by unitarity of every paired spin contraction. Spin rotations act orthogonally on the three Pauli components by conjugation, so the sum is invariant.

| Identity used | Justification and check |
|---|---|
| Ward | Permute the annihilation sites of three designated pairs in all six ways with **plus** signs. For fixed spins two selected spins coincide. Swapping those two assignments pairs opposite annihilator signs, including repeated-site zeros. Every row separately sums to zero in the spin-resolved normal basis. No stationarity assumption |
| Translation | One common displacement on all sites of a term. The verifier subtracts the two coordinate minima. The source replay checks every displacement against its stored class |
| Point group | Average all eight maps $(x,y),(-y,x),(-x,-y),(y,-x),(-x,y),(x,-y),(y,x),(-y,-x)$. Quarter-turn and $x$ reflection generate them. Each fixes the origin and density, permutes the four neighbors, preserves CAR and conjugates translations to translations. Negative-axis Hermitian bonds translate back to positive ones. All eight energy comparisons and all 64 compositions checked |
| Adjoint | $\operatorname{Re}\omega(Y^\dagger)=\operatorname{Re}\omega(Y)$. Only the whole product is reversed. The Hamiltonian is Hermitian, and real symmetric coefficients pair the two orders |
| Density and PH | Only $\omega(N_0)=1$ is substituted. No PH operation, spin average, time reversal, point-group invariance of the input state, or $[H,\cdot]$ constraint is used |

A rotation need not fix the anchored $h_{\rm std}$ literally. Equality of its **expectation** on TI states suffices. The certificate takes the average on observables, so anisotropic states and states with complex correlations remain covered.

## 3. Exact reconstruction from JSON

In block order $A_1,A_2,B_1,B_2,E$, the eight orientation coefficients in the order of Section 2 are
`++++++++`, `++++----`, `+-+-++--`, `+-+--++-` and `+0-0-+00`. The positive weights are $(1,1,1,1,2)$. For row $(i,p)$ take $\sum_g\phi(g)X_{gp\,i}$, with $p=0,1$ denoting identity or quarter-turn. Each column $j$ of the signed hex triangular factor $L$ combines these rows with coefficients $L_{rj}$. The sum of weighted column squares is PSD exactly, with matrix $wLL^\top$. The factors are square with strictly positive diagonal. Projection may create operator dependencies without affecting positivity.

I computed every row dot product and expanded the two group sums by grouping the 64 ordered orientations by $(gp)^{-1}(hq)$. Both orders of different rows within a seed are included. For distinct seeds the other order contributes the same real averaged expectation. The CAR engine branches on adjacent annihilator-creator inversions, reconnects spin labels on a contraction, counts two for a closed spin loop and tracks the final permutation parity. A second engine inserts explicit spin-orbitals into sorted creator and annihilator lists and compares coefficients. Identical site-equality patterns share one expansion by injective relabeling. The JSON reconstruction takes no classes, coefficients, hints or checkpoints from Lean.

| Input and sector | Block dimensions | Unordered seed pairs × 8 | Wick terms |
|---|---|---:|---:|
| A charged | 130, 69, 115, 82, 197 | 68,120 | 73,742 |
| A adjoint | 130, 69, 115, 82, 197 | 68,120 | 90,979 |
| A triplet | 37, 21, 34, 23, 57 | 5,624 | 13,710 |
| B charged | 150, 80, 131, 97, 228 | 90,600 | 97,143 |
| B adjoint | 150, 80, 131, 97, 228 | 90,600 | 117,375 |
| B triplet | 39, 23, 36, 25, 61 | 6,240 | 15,120 |

Use $s=2^{80}$, $b=8s=9671406556917033397649408$, and $m_D$ the real expectation of $E(D)$ averaged over the eight group elements with weight $1/8$. Add eight times each JSON Ward multiplier times the six-term zero identity to the weighted SOS $Q$. Write $c_0,c_1,c_2,c_3$ for the unit, density, directed nearest-neighbor and repeated on-site pair coefficients. Then $c_1=-8\mu$ exactly. This $\mu$ is a scaled density multiplier, with no physical chemical-potential term added to $h$.

Since $m_0=m_1=1$, $m_3=2\omega(n_\uparrow n_\downarrow)$ and $e_{\rm std}=-4m_2+4m_3$, set $F=c_0+c_1$, $r_2=c_2+4b$, $r_3=c_3-4b$, $r_i=c_i$ for the remaining classes. Every fermion has norm at most one by CAR, so $|m_D|\le 2^{|D|}$. Consequently
$$
0\le Q=b\,e_{\rm std}+F+\sum_{i\ge2}r_i m_i
\le b\,e_{\rm std}+F+R,\qquad R=\sum_{i\ge2}2^{|D_i|}|r_i|.
$$
The two fractions are precisely $-(F+R)/b$ reduced to lowest terms. The nonzero residual makes the norm estimate part of the proof.

| Quantity | A | B |
|---|---:|---:|
| Triangular integers | 84,470 | 112,078 |
| Ward rows / terms | 2,121 / 12,726 | 2,634 / 15,804 |
| Canonical classes / nonzero residuals | 14,742 / 14,621 | 18,483 / 18,329 |
| $\mu$ | 4835701562888792149747436 | 4835703093981456499253921 |
| $c_0$ | 44053148010528574955131360 | 44041602595191530811810272 |
| $F$ | 5367535507418237757151872 | 5355977843339878817778904 |
| $r_2$ | 17491281763856 | −4187536219440 |
| $r_3$ | 34504062716688 | 31958637767640 |
| $R$ from degree 1 | 405398077368960 | 533032395634640 |
| Degree 2 | 12510441088001920 | 50032935286221664 |
| Degree 3 | 69609607289547008 | 215570615245760960 |
| Degree 4 | 67835675047942400 | 320137191303331456 |
| Degree 5 | 12009342735707136 | 16184873173628416 |
| **Total $R$** | **162370464238567424** | **602458647404577136** |

**Strictness.** In the physical CAR algebra the two number operators are commuting projections. Thus $0\le2 n_\uparrow n_\downarrow\le N_0$, giving $m_3\le1$ instead of the generic 4. Both $r_3$ are positive. Replacing just that allowance saves $3r_3/b>0$, respectively $6469511759379/604462909807314587353088$ and $11984489162865/1208925819614629174706176$. Every TI density-one state, including any translation-averaged tile product, strictly exceeds both reported floors. This extra margin is outside the staged theorem.

## 4. Static Lean audit

I reviewed the handwritten source and used `static_lean_audit.py` to read every line, parse the generated literals and check segment statements. There are **102 Lean files, 9,877 lines**, 58 occurrences of `decide +kernel` (48 run checks, 8 controls, 2 group facts), and zero occurrences of `sorry`, `axiom`, `native_decide` or `partial`. The import chain ends at `Init`. No Lean tool was invoked.

| Source | Audit result |
|---|---|
| `Hubbard.lean` and `Hubbard/Algebra.lean` | Root imports PH. Lines 89–96 define a ring involution and spin-resolved CAR on `Int × Int` with the correct same-site **and** same-spin delta. Creator CAR follows by adjoint. `E_mul` and `pauli` derive contractions and the six-term zero |
| `Hubbard/State.lean` | Lines 301–312 require additivity, unit normalization, adjoint symmetry, positivity on squares, and simultaneous translations of all normal words. Lines 449–594 sum eight images, derive the norm bound, positivity and Ward identity. `comps` uses $2,2,1$ |
| `Hubbard/Check.lean` and `Walk.lean` | The checker checks class lengths, coordinate masks, image and row data. `Acc` (Walk 326) represents both packed integers by nonnegative lane sums bounded by a total. `Good` propagates their value through translations, contractions and `prodF` |
| `Hubbard/Pack.lean` and `Gram.lean` | Factor magnitude $\le 2^{46}$ and at most 512 columns imply Gram magnitude $\le2^{101}$ within the signed 112-bit lanes. Weight bounds fit 128 bits. `PV_eq`, `AA_nonneg` and `tri_full` connect the orientation loop to column squares including off-diagonal multiplicity |
| `Hubbard/Sound.lean` | `kstep_good` validates common rotation and optional swap via averaged symmetry and adjoint. The outer loops, Ward and symmetry continuations preserve the invariant. `stop_good` requires equality of all three accumulators |
| `Hubbard/Bound.lean` | Lines 20–26 define number, Hermitian hopping on $+x,+y$ and $+8n_\uparrow n_\downarrow$. Lines 92–126 yield `cv3` equal to 16 times double occupancy and `cv2` equal to twice the two-bond hopping sum. `final_sound` (230) includes both head errors and all tails |
| `Hubbard/Reach.lean` and `PH.lean` | `EnergyBound` (17) quantifies over all such states with TI and mean density one. `Reach.bound` (124) uses $\mathrm{cv}_3-\mathrm{cv}_2=2S.w(M.ham)$ and cancels positive scales. `w_hamPH` (27) proves the $-2$ shift using density and normalization alone |
| `HalfFilledHubbardU8/Data/*.lean` (45 files) | Parsed class table, all images, rows, projected weights, 167,582 factor digits including padding, pair hints, Ward and symmetry data, and 132 accumulator values. All agree with A up to allowed representations |
| `HalfFilledHubbardU8/Run/*.lean` (44 files) and `HalfFilledHubbardU8.lean` | Checked all segment endpoints, row counts, static checks and `last`. Lines 67–116 use `Reach.zero` through `h43` and `Reach.bound`. Lines 122–134 expose the standard and PH results |
| `Controls.lean` | All eight predicates independently evaluated false under the source semantics in Python. Details below |

**Nonvacuity and scope.** Take the physical CAR algebra as a ring with adjoint, $K=\mathbb R$, and $S.w=\operatorname{Re}\omega$. The compatible normalized local traces give one explicit TI density-one state. Every physical TI state at this density supplies the listed hypotheses. The abstract ring need not support division by two. `E_docc` first doubles the relation and cancellation occurs in the ordered target. No construction of the infinite CAR algebra, existence of a thermodynamic limit, or ground-state attainment is required by the source. These physical interpretations are external to the theorem.

**Replay.** Starting at zero, segments 0–17 complete 130 charged rows, 18–35 complete 130 adjoint rows, and 36–39 complete 37 neutral rows. The independent CAR engine agreed with the signed multiset of each encoded product. All 178,431 pair steps, 12,726 Ward steps and 5,036 steps for 2,518 symmetry transfers matched the translation hints. For 331 Ward rows I had to compare representatives under a common rigid motion, optional adjoint and pair permutations, keeping the selected triple distinguished. All matched. The 44 triples `P0,N0,S0` through `P43,N43,S43` agree exactly. $S_{43}=3416456206316776402765805584<2^{128}$. The 17,260 table entries reduce to 14,742 canonical classes. With $\lambda=32s$, the final integer comparison is tight and implies
$$
-(41933872420224234341557:K)\le75557863725914323419136\, S.w(M.ham).
$$

**Negative controls.** The unit and approximately $10^{-6}$ improvements, sign swap, doubled scale and omitted symmetry segment all fail the final comparison. The first segment ends at state 1, distinct from state 2. Reading it as adjoints fails the first class lookup. Empty Ward input cannot move state 40 to 41. The segment and empty-Ward endpoint tests establish sensitivity to this trace. They do not prove the identities are indispensable to every proof, or that a stronger bound is impossible.

## 5. Adversarial tests and actions

| Independent rejection stage | A | B |
|---|---:|---:|
| Input, model, factor or Ward structure | 19 | 19 |
| Exact density coefficient mismatch | 18 | 18 |
| Reconstructed fraction differs from external target | 14 | 14 |
| **Rejected / attempted** | **51 / 51** | **51 / 51** |

Each set includes 49 changed inputs and two changed external targets. Tests flip a single diagonal bit in every block, reverse off-diagonal signs, exchange charged sectors, change seeds and Ward data, and challenge scale, density and parsing. Only explicit verifier rejections count. The suite checks equality with a specific certificate value, so even a true weaker external bound fails that equality test. The results apply to the tested mutations. The separate ordering challenge is excluded from the count.

Python 3.14.8 produced byte-identical stdout for `-I -B`, `-I -O -B` and `-I -B -W error` in fresh processes. All had status zero and empty stderr.

| Program | Bytes | SHA-256 of stdout in each mode |
|---|---:|---|
| Exact verifier | 3169 | `7cba063e9594b00bcf88b62f463a91395fb7399ddbab497b96f79c41a388b6c9` |
| ED | 1700 | `daff7fd3b749b7a31db324180008e05fd40e48414a544f51f492ee9661b80f37` |
| Static replay | 876 | `07755034b0b7588ef0853b784be53f9dd463bb71d0c5b47ed689b2fb90486426` |
| Mutations | 6355 | `fc8bc049eb4a5aff123a7ef2ebf24f49b08d18a44f2fcff71809a8c227fdaab3` |

Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4.py` from this directory to regenerate [R4.json](R4.json), including per-case outcomes, input hashes, source digest and all three hashes per program. Use `sha256sum -c SHA256SUMS` for deliverable integrity. The computational checks used only Python standard-library arithmetic, no GPU, no Lean invocation, and no snapshot or network writes. Neither staged Python file was opened or imported.

**Recommended actions**

1. Specify the marked pair, sandwiched triplet, orientation vectors and residual rule alongside each JSON. Publish the exact target keyed by the compressed file digest. Investigate the older mismatch against that digest and the caller's target before changing any witness.
2. Cite Han's Eq. (5) and Table 2 with the standard convention. Keep periodic multigraph results separate from open-cluster bounds.
3. Label the existing Lean statement as covering A only. A separate kernel audit would be needed for a kernel-acceptance claim. A formal claim for B also needs its own generated data and theorem.
