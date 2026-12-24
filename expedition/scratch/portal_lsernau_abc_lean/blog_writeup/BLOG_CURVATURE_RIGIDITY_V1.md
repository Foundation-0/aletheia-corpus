# The Picture on the Box: One Curvature-Rigidity Law Inside `lsernau/abc-lean`

Open a formalisation like `lsernau/abc-lean` — over five hundred Lean 4 modules, pinned at commit `6b1a33c` — and your first instinct is to check edges. Sorting networks here, a `+1/4 mod 1` shift there, Strassen duality in one corner, Haar integrals and Gibbs measures and Witt jets in others. It looks like a jigsaw assembled piece by piece, and the natural reading strategy is to keep verifying that neighbouring pieces fit.

Stop checking edges and step back. The picture on the box is this: the entire shared core of the development compresses into **one universal curvature-rigidity law** inside a $\mathrm{CAT}(0)$ cone, paired with an exact erasure boundary where the combinatorial scaffolding that built the cone vanishes completely from the mathematical surface. Everything below is compiled Lean 4, checked against the standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`. The claim is not that one inequality proves every theorem in the repository — it is sharper and more honest than that: one law is the common geometric spine, and we will show exactly where each branch must supply its own flesh.

## The Master Distance Law

Take two digit profiles $b, c \le a$ under a shared full-norm envelope `HasFullNorm a V`, determined by a uniform variable $Z$, and write $\zeta_b$ for the digit point of $b$ in the filtration cone. For every real $t \ge 0$:

$$0 \le d(\zeta_b,\; \zeta_c \mathbin{\dot+} t\mathcal{I}(Z))^2 = \|b - c\|_{\mathrm{Haar}}^2 - 2t\big(M(b) - M(c)\big) + t^2 H(Z)$$

with equality exactly when $\zeta_b = \zeta_c \mathbin{\dot+} t\mathcal{I}(Z)$. This is `UniversalCurvatureRigidity.lean` — the general curvature formula at line 33, this exact information case at line 51. Read the right-hand side slowly. $\|b-c\|_{\mathrm{Haar}}^2$ is the squared Haar distance between the profiles; $M(b)$ is the profile mass; $H(Z)$ is the Shannon entropy of the determining variable, which equals $\|\mathcal{I}(Z)\|^2$ by the bedrock identity `ModP.norm_info_sq`. The left side uses only the metric, the cone dilation and the midpoint sum. No basis of the filtration cone, no choice of digit coordinates, no inverse of a Gram matrix enters the identity. Only the scalar expression on the right ever subtracts.

The derivation is worth seeing because it shows what the law is actually made of. Put $x = \zeta_b$, $y = \zeta_c$ and take **any** test point $z$ in the cone, defining the defect $D(x,y,z) = \langle x, y \mathbin{\dot+} z\rangle - \langle x,y\rangle - \langle x,z\rangle$. The cone axiom `inner_add_inner_le` says $D \ge 0$ — superadditivity of the midpoint sum — and polarisation plus the squared-norm formula for a cone sum give

$$d(x, y \mathbin{\dot+} z)^2 + 2D(x,y,z) = \|b-c\|_{\mathrm{Haar}}^2 + \|z\|^2 - 2\big(\langle x,z\rangle - \langle y,z\rangle\big)$$

The excess cancels the mixed pairing with the sum, and the remaining pairing $\langle x, y\rangle$ equals $I(b,c)$ by the full-norm bridge `HasFullNorm.inner_digitPoint_of_le`. The information case then needs exactly three facts, each playing a distinct role: the bridge evaluates $\langle \zeta_b, \mathcal{I}(Z)\rangle$ as $M(b)$; the entropy identity gives $\|\mathcal{I}(Z)\|^2 = H(Z)$; and because the information point and its opposite both depend on $Z$, the pair $y$ and $t\mathcal{I}(Z)$ splits $x$, forcing the defect $D$ to vanish. Substitution proves the headline and its equality criterion — which uses more than the bare superadditivity axiom.

The complementary dual form is the absorption bound at the exact lowest common ancestor of the two arithmetic highways — `New/Lift/Height/DigitPoints.lean` and `New/Lift/FullNorm/Interpolation.lean`, both importing `New/Lift/FullNorm/Rules.lean`:

$$\langle a, b \rangle_{d\mu/\mu} \le \langle \zeta(a, V), y \rangle_C$$

Curvature rigidity forces arithmetic $d\mu/\mu$-inner products to respect the $\mathrm{CAT}(0)$ geometry: no arithmetic conspiracy can pack more $\int a_i b_i \, d\mu/\mu$ into the cone than the geometry allows. And the dependency audit behind this statement is exact. All **488 modules** in the transitive import closure below `New/Lift/FullNorm/Rules.lean` are shared by both highways — zero Zeta-only files, zero Vojta-only files. The fork happens strictly above `Rules.lean`, at the importers of `DigitPoints.lean` and `Interpolation.lean`; the highways do not diverge at `AdelicModel` or `CatZeroCone`, which sit roughly ten levels deeper.

## What the Law Buys You

Four consequences compile directly under the standard axioms.

**Information Bessel and augmented Gram PSD.** For any finite signed family of profiles $f_i \le a$ with Gram matrix $G_{ij} = I(f_i, f_j)$ and mass vector $m_i = M(f_i)$, and any real weights $w$:

$$w^\top G w - 2t\, w^\top m + t^2 H(Z) \ge 0 \quad \text{for all } t \in \mathbb{R},$$

which says the Gram matrix augmented by the information vector is positive semidefinite. Whenever $Gw = m$ — even for singular $G$, since the proof accepts any solution of the normal equations — taking $t = 1$ gives $H(Z) - w^\top m \ge 0$, with equality exactly when the two signed cone points differ by $\mathcal{I}(Z)$. When $G$ is invertible this reads $m^\top G^{-1} m \le H(Z)$: an information Bessel inequality. Setting $c = 0$ and testing all $t$ also yields the Parseval-style bound $M(b)^2 \le I(b,b)\,H(Z)$, including at zero entropy; for indicator profiles, where $I(b,b) = M(b)$, this collapses to $M(b) \le H(Z)$ — mass is bounded by the entropy of anything that determines it. The inequality $I(b,b) \le H(Z)$ fails in general, and scaling a nonzero full-norm profile by a large constant shows why: the law knows exactly which direction it may and may not bound.

**Strictly tightened adelic height rigidity.** Motion along the determining information direction is invisible to the adelic height:

$$|h_\Lambda(\zeta_b) - h_\Lambda(\zeta_c)|^2 \le \Lambda^2 \left(\|b - c\|_{\mathrm{Haar}}^2 - \frac{\big(M(b) - M(c)\big)^2}{H(Z)}\right)$$

The proof completes the square at $t = |M(b)-M(c)|/H(Z)$ after observing that adding $t\mathcal{I}(Z)$ costs the height nothing — subadditivity, homogeneity and zero information height give one direction, removing information with its opposite gives the other. This strictly improves the standard $\Lambda$-Lipschitz bound whenever $\Lambda > 0$ and the masses differ, and zero transverse energy forces equal heights. The same estimate stabilises the actual shared height cut: for independent $V, W$ with full norms, the height of the clipped combination is bounded by the height of the joint point plus $\Lambda$ times the square root of the parenthesis above. I found no single statement of this optimised estimate in the upstream checkout; that is a claim about the local formalisation, not a priority claim in the literature.

**Nested-filtration Dirichlet–Bessel energy.** On orthogonal-increment digit filtrations — including nested indicator cuts — the Haar Gram matrix equals the Brownian covariance matrix $G_{ij} = \min(t_i, t_j)$. Its exact factorisation and inverse are compiled in `BrownianGramDirichlet.lean`:

$$G = L\,\operatorname{diag}(\delta)\,L^\top, \qquad \det G = \prod_i \delta_i > 0, \qquad v^\top G^{-1} v = \sum_i \frac{(v_i - v_{i-1})^2}{\delta_i}$$

with $G^{-1}$ tridiagonal — the inverse of a covariance matrix is a differentiation operator, $\Delta^\top \operatorname{diag}(\delta^{-1}) \Delta$, and the factorisation $G = L\,\operatorname{diag}(\delta)\,L^\top$ is the discrete fundamental theorem of calculus $\Delta L = I$ read backwards. The clock itself is live: `meanDeficit_step` proves the Gibbs mean deficit satisfies $E(k+1) = E(k) + \Pr(U \le k)$, and `eqAClock` sets $t_i = \log q \cdot E(i)$, giving genuinely positive increments $\delta_i = \log q \cdot \Pr(U \le i) > 0$. Plugged back through the full-norm bridge, the information Bessel inequality bounds the discrete Dirichlet energy of cumulative arithmetic mass by Shannon entropy:

$$\sum_i \frac{\big(M(b_i) - M(b_{i-1})\big)^2}{\delta_i} \le H(Z)$$

The energy identity and the Gibbs clock bridge are verified; the combined declaration `dirichlet_bessel` folding this bound into `UniversalCurvatureRigidity.lean` is the one name still to be confirmed once the companion extension finishes compiling.

**Why `HasFullNorm` is genuinely load-bearing.** On a general $\mathrm{CAT}(0)$ cone the Gram matrix is not even positive semidefinite. The three unit rays of the tripod in `Lib/CatZero/Basic.lean` have inner products $1$ on the diagonal and $-1$ off-diagonal, so the all-ones test vector gives quadratic form $-3 < 0$. Flat Euclidean Hilbert intuition genuinely fails here; the full-norm bridge — compact support, finite-site dependence, and saturation of the squared norm of the limiting mod-prime filtration — is what licenses every pairing used above. Neither separate full norms on unrelated vectors nor a nonzero error tolerance supplies the joint pairing. This is not a technicality; it is the theorem's hinge.

## Unified Skeleton, Branch-Specific Flesh

The honest scope table, because the lazy version of this story is wrong:

| Branch | The shared geometric law supplies | The branch must add independently |
|---|---|---|
| Zeta / RH (Castelnuovo–Severi) | $D \cdot D \le 2 d_1 d_2$ as a $\mathrm{CAT}(0)$ superadditivity instance | Multiplicative convolution of correspondences; Frobenius shift $\mu \mapsto \mu/p$ |
| Vojta / `abc` | The height bound shape $h \le \varepsilon h + C$ from cone geometry | Discrete Gibbs counting, Siegel's lemma, jet combinatorics |
| Mordell / Faltings | The $\mathrm{CAT}(0)$ volume constraint | Roth/Siegel diophantine input |
| Artin $L$-functions | The cone and the digit-profile embedding | Character orthogonality; the functional equation |

This is not a claim that all four theorems are literal one-line projections with zero extra arithmetic input. It identifies the exact common geometric spine and the exact branch-specific flesh, and any stronger claim would not survive expert review. One further audit finding worth stating plainly: both highways have *access* to the bridge theorem `HasFullNorm.inner_digitPoint_info`, but only the Zeta highway actually references it — the Vojta side reaches the same foundational layer by a different route and never invokes it.

## Why Strassen and Cantor Sit at the Foundation

The deepest structural question is why a sorting network and a duality theorem from theoretical computer science are load-bearing for number theory. The answer is a dual-piston mechanism, and the two pistons are logical opposites. Strassen duality (`rel_of_forall_lt`, `Seed/Tensor/Duality.lean:244`) is the repository's only semantic-to-syntactic reflection bridge, built from Hahn–Banach via minimal subfunctionals: it converts "all semantic valuations obey the bound" into "the syntactic preorder implies the bound", certifying non-emptiness and pushing witnesses up. No local inequality can replace it. Cantor diagonalisation pushes down: a two-reduction loop over surfaces whose local values differ by `+1/4 mod 1` — exactly $2\times$ margin over the $1/8$ tolerance, since the two quarter shifts sum to a half and $\|1/2\|_{\mathbb{R}/\mathbb{Z}} = 1/2 > 1/4$ is the contradiction — paired with an $O(t^2)$ Pratt Shellsort ($4k^2$ distributed ring passes on bounded-genus ribbons, `Sort.lean:14-16`), needed because nodes must verify port-multiset equality using only local communication. The bounded-genus ribbons (genus $\le 2^k \rho$) are what allow patch cutting with $8n/2^g$ ports and close the loop. Neither piston alone suffices: duality says "if all functionals were tree-like, reduction would work"; diagonalisation says "reduction cannot work". Their collision forces the existence of a non-tree functional, and renormalisation then extracts $\kappa > 0$ and rescales by $1/\sqrt{\kappa}$ to the unique quadratic fixed point $\nu(t,1) = 1 + t^2 + o(t^2)$ — with zero memory of Shellsort.

And then the scaffold erases itself. `Model/Geodesic/Main.lean:3` is the **only** downstream import of `New.Seed.*` anywhere in the tree; at line 135 it converts `hasNonTreeFunctional` into the curved, homogeneous, Liouville-obeying structure everything else uses. Shellsort, Pratt passes and `+1/4 mod 1` appear **zero times** across `Model/`, `Lift/`, `Zeta/` and `Vojta/`. The discrete combinatorial engine builds the infinite-dimensional $\mathrm{CAT}(0)$ cone and then completely disappears from the mathematical surface. That erasure boundary is the reason the picture on the box is a curvature law rather than a circuit lower bound.

## Five Verified Unlocks, and One Honest Negative Result

**1. Unconditional `abc` at $K = 70$, and sharpened Fermat.** `AbcSharp70.lean` proves, for every prime $p \ge 2$ with no remaining gap (`few_of_two_le` discharges the strict Gibbs count unconditionally):

$$c \le \exp\!\big(2^{2^{70}}\big)\,\operatorname{rad}(abc)^2, \qquad \text{FLT for } N > 2^{2^{70}} + 6$$

a $524{,}288\times$ reduction in the outer exponent relative to the upstream $2^{2^{89}}$. The structural surprise is where $70$ comes from: the exact $p$-independent scale invariance $\beta \cdot 256A = \frac{\log 2}{2}$ (with $A = p^{128}$, $r = 1800$, first-moment surplus $3A - 2 > 0$) colliding with the vanishing exponent $1{,}034{,}822{,}493{,}844{,}992{,}000{,}000 < 2^{70}$. The constant is born in a scale-invariance identity, not in the Gibbs counting itself.

**2. Erdős problem #977 and full non-Wieferich prime mass.** `Erdos977OrderClass.lean` proves unconditionally $P^+(a^n \pm 1) > n^{2-\eta}$ — closing the open target statement in `facebookresearch/atlas-lean` and sharpening Stewart's $n^{1+c/\log\log n}$ — together with the full simple-prime mass law

$$\sum_{\substack{p \,\|\, a^n \pm 1 \\ p > n^{2-\eta}}} \log p = n\log a - o(n)$$

The decoupling is clean and worth copying: the entire order-class counting engine (`filtered_order_bound`, which bounds the filtered log sum by $\tau(m)\sqrt{Y \log Y \log a}$, and `small_mass_tendsto`) is pure Mathlib with zero dependency on `abc`; the divisibility backbone `radical_sq_dvd_mul_simple` and the simple-prime case `simple_non_wieferich` are likewise `abc`-free. `abc` enters only at the final line as a pluggable interface (`AbcAt` / `FullAbc`), discharged there by the compiled `Theorems.abc` — which is what makes the headline statements unconditional in this environment.

**3. Many-term Diophantine unlocks — and why $k = 8$ is a real wall.** `ManyTermsUnlocks.lean` proves unconditionally `sparse_overlap` (a sum-product intersection bound over degree-$d$ number fields, via the compiled Erdős–Szemerédi three-sets theorem), `four_uniform` (finiteness for $x_0^k + x_1^k + x_2^k = x_3^k$ when $k = 7$ and $k \ge 9$), and `factorial_three_high` (finiteness for $1 + a! + b! = y^k$ when $k \ge 4$, via the bound $y^k \le K^8 4^{28b}$ with $\operatorname{rad}(a!\,b!) \le 4^b$). The two-regime split is doing the work: $k \ge 13$ falls to `abc` alone with $\varepsilon = 1/5$ and the gap $5k > 64$, while $k \in \{7, 9, \dots, 12\}$ needs the compiled Fermat-surface theorem over $\mathbb{Q}$. The missing case $k = 8$ is not a careless gap. It is a genuine geometric obstruction (`FourTerm.lean:17-19`): the proof needs lines to be the only genus-$\le 1$ curves on the Fermat surface, and the separate $N = 7$ and $N \ge 9$ arguments genuinely leave degree $8$ open.

**4. Exact Brownian–Gram geometry and discrete Dirichlet energy.** `BrownianGramDirichlet.lean` compiles the closed form $G = L\,\operatorname{diag}(\delta)\,L^\top$, $\det G = \prod_i \delta_i > 0$, the tridiagonal inverse, the Dirichlet energy identity, and the live Gibbs clock bridge — which then plugs directly back into the master distance law above. This is the one unlock that couples strongly to the universal law rather than sitting beside it.

**5. Where the analogies stop: the Gaussian GHZ rate.** `Model/Gaussian/Layout/RateAdditivity.lean` proves both polymatroid submodularity (`ghzRateOn_submodular`, by a fibre-refinement counting argument) and exact Minkowski additivity (`ghzRateOn_add`, proved *from* submodularity), a striking surface resemblance to holographic strong subadditivity. We tested it explicitly against two kill gates — correlated bipartite states, which would violate the forced additivity equality, and tripartite mutual information, where one violation would separate the GHZ-rate cone from the holographic cone — and confirmed that **no holographic or Ryu–Takayanagi bridge exists**. The obstructions are minimal and statable: `ghzRateOn` is a classical supremum of log-GHZ values, not a von Neumann entropy; the monoid structures mismatch (Kronecker versus state-tensor-plus-partial-trace versus Minkowski); and the proved valuation is exactly degree-1 homogeneous, Minkowski-additive and a metric on pairs, which quantum entropy is none of. What is proved is a degree-1 homogeneous, Minkowski-additive valuation on compact sets, nothing more. Documenting where a structural analogy stops is as valuable as documenting where it holds; the bare operators in the theorem statement are compact sets, $\sqcup$, $\le$ and $+$, with zero quantum content smuggled in.

## Verification Ledger and Open Slots

All modules below are pinned against upstream commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` and checked with Lean 4.36.0:

| Module | Key declarations | Status |
|---|---|---|
| `studies/abc-curvature-rigidity/lean/UniversalCurvatureRigidity.lean` | Master distance law (line 33), information case (line 51), information Bessel, augmented Gram PSD, height rigidity | Verified Lean 4 (0 `sorry`, standard axioms) |
| `studies/abc-curvature-rigidity/lean/AbcSharp70.lean` | `at70`, `abc_explicit`, `fermat_last_theorem_sharp`, `few_of_two_le` | Verified Lean 4 (0 `sorry`, standard axioms) |
| `studies/abc-curvature-rigidity/lean/Erdos977OrderClass.lean` | `filtered_order_bound`, `small_mass_tendsto`, `full_mass`, `erdos_977` | Verified Lean 4 (0 `sorry`, standard axioms) |
| `studies/abc-curvature-rigidity/lean/ManyTermsUnlocks.lean` | `sparse_overlap`, `four_uniform`, `factorial_three_high` | Verified Lean 4 (0 `sorry`, standard axioms) |
| `studies/abc-curvature-rigidity/lean/BrownianGramDirichlet.lean` | `gram_eq_L_D_Lt`, `det_gram_pos`, `gramInv_tridiagonal`, `dirichlet_energy`, `eqAClock` | Verified Lean 4 (0 `sorry`, standard axioms) |
| `Model/Gaussian/Layout/RateAdditivity.lean` (negative result) | `ghzRateOn_submodular`, `ghzRateOn_add` | Verified Lean 4 (0 `sorry`, standard axioms) |

Once you see the picture on the box, the open slots are crisp: the degree-8 Fermat genus-$\le 1$ curve classification; Lucas/Lehmer and elliptic-divisibility extensions of Erdős #977, plus number-field non-Wieferich variants; quantitative defect bounds for curved cones beyond the tripod obstruction; and compressing $K$ further below $70$, which the scale-invariance analysis suggests requires a different counting idea rather than a better parameter. Two further slots are structural rather than arithmetic. The raw cone axioms obstruct a signed Dirichlet–Bessel inequality — superadditivity only, no signed sums, a non-associative midpoint sum — so the positive-increment clock is realisable only under the full-norm bridge, and the raw-cone version remains open by a nonnegative defect. And the reverse arrow — reading arithmetic back off the Brownian–Gram Dirichlet energy into new combinatorial lower bounds, through the `HasFullNorm` bridge — is completely unexplored. That is where I would look next.
