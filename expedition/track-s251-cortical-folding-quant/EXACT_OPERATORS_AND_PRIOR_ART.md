# Stage-1 Exact Operators & Prior-Art Audit — Cortical Gyrification Operators for Sub-2-Bit Quantization

Track: `track-s251-cortical-folding-quant` (Stage 1: research + proof-of-concept, CPU-only, ≤1.5 GiB RAM).
Companion files: `exact_folding_oracle.py` (pure-stdlib exact-Q verifier), `bench_cortical_folding_stage1.py`
(empirical Stage-1 benchmark), `STAGE1_RESULTS.json`, `STAGE1_REPORT.md`.

---

## 0. Honesty contract (read first)

1. **Novelty accounting defaults to `N0`.** Every operator below is tagged `N0` (known prior art /
   classical mathematics), `N1-candidate` (plausibly unformulated as stated, pending a full Stage-2
   literature sweep), or `N2` (no candidate in this Stage). *This Stage claims at most two `N1`-candidates
   and they are explicitly flagged as unverified until the Stage-2 prior-art check.*
2. **Zero biological handwaving, zero numerology, zero smuggling.** The cortical papers
   (Mota & Herculano-Houzel 2015; Tallinen–Mahadevan 2014/2016; Van Essen 1997; Bok 1929;
   Pang et al. 2023) are used only as *sources of exact stripped mechanisms*. No biological exponent
   (5/4, 1/3, ...) is imported into any theorem. The only constants that appear in our exact
   statements are `2` (triangle inequality), `12` (uniform-quantization second moment), `4^b`
   (bit depth), and elementary combinatorial identities. Every place a cortical law *could* have
   been smuggled in and was not, is marked explicitly.
3. **Fail-closed falsifiability.** Each operator carries pre-registered kill gates
   (`PASS` / `PARTIAL` / `FALSIFIED`) evaluated out-of-sample in `bench_cortical_folding_stage1.py`
   and constructively in `exact_folding_oracle.py`. Negative results are reported as such.

**Bottom line up front (honest, updated after Stage-1 ran):** the *exact mathematics* of O3 and O4
is classical (weighted group-scaling bounds; the unique-decoding / minimum-distance condition of
coding theory). O1 is elementary linear algebra. O5 is Zador–Gersho high-rate theory. The
`N1`-candidate surviving Stage-1 is **only** O4's packaging as a quantitative GI design rule for
folded (space-filling-curve) VQ codebooks under noise (empirical verdict: PASS, threshold sharp).
The other candidate — **O2 as a joint zero-overhead tension-folding operator** — was **falsified
for plain output MSE** by Stage-1's own Testbed A (obstruction O-C: it degenerates to the
classical O3 scale-sorting; the co-activation term is inactive; its zero-overhead fusion remains
exact and verified). O5 was **falsified at 2.0 bpw** (obstruction O-Z: high-rate asymptotics at
low rate). If a Stage-2 literature check finds the surviving O4 packaging already published, the
track collapses to `N0` + benchmark, and we will say so.

---

## 1. Stage-A: domain stripping (biology → exact mechanics)

### 1.1 Mota & Herculano-Houzel (2015 *Science*): $A_t\sqrt{t} = k\,A_e^{5/4}$

* **Biological content:** total cortical area $A_t$ scales with exposed area $A_e$ as $A_e^{5/4}$,
  with a thickness $t$ dependent prefactor — more surface can be packed into a fixed skull volume
  only by folding, and the folding is thickness-limited.
* **Stripped mechanism (all we use):** *capacity of a "surface" (codebook) inside a fixed
  "volume" (bit budget / tile) is bounded by a spacing floor.* Increasing codebook capacity inside
  a fixed region forces the minimum inter-codeword spacing down; below a noise-determined floor the
  extra capacity is *unusable* (Sec. 2.4).
* **Explicitly NOT used:** the exponent $5/4$ and the universal constant $k$. We derive no scaling
  law and import none. Our capacity statement (Thm. O4-i) is an exact integer packing frontier.

### 1.2 Tallinen–Mahadevan (2014 *PNAS*; 2016 *Nature Physics*): Biot elastic buckling,
$\lambda^* \propto t\,(\mu_g/\mu_w)^{1/3}$

* **Biological content:** a growing soft shell on a stiffer base buckles at a wavelength set by
  thickness and stiffness contrast; folding beyond that wavelength is suppressed, folding below it
  is unstable/aliased.
* **Stripped mechanism (all we use):** *there exists a wavelength floor $\lambda^*$ set by an
  effective "noise thickness" $\sigma_q$; codebook fold spacing must respect $\lambda \ge \lambda^*=
  2\sigma_q$ or decoding aliasing appears.* Our $\lambda^*$ comes from the triangle inequality
  (classical unique-decoding), **not** from elasticity. The Biot $1/3$ power and the stiffness
  contrast are **not** modeled; $\sigma_q$ is defined exactly in Sec. 2.4 (adversarial perturbation
  radius on the decoder input).
* **Explicitly NOT used:** the $1/3$ exponent, the growth-strain mechanics.

### 1.3 Van Essen (1997 *Nature*): axonal-tension morphogenesis

* **Biological content:** strongly interconnected cortical areas are pulled together during
  folding; wiring length is minimized while areas remain self-avoiding.
* **Stripped mechanism:** a *wiring-energy minimization over channel placements*,
  $\mathcal{E}_{\text{wire}}(\pi) = \sum_{i,j} W_{ij}\, d_{\text{tile}}(\pi(i),\pi(j)) +
  \gamma \sum_b \mathrm{Var}_{i\in b}(\log \sigma_i)$, where $W_{ij}$ is the **exact off-diagonal
  co-activation covariance** measured on calibration data, $d_{\text{tile}}$ is tile (group)
  co-membership distance, and $\sigma_i$ are per-channel scales — a quadratic-assignment /
  graph-seriation problem (spectral + local search, both classical `N0`).
* **The exact zero-overhead fact that makes it a quantization operator** (Thm. O1): the placement
  is a *permutation of hidden channels*, and permutations are the **maximal** transformations that
  commute through elementwise nonlinearities — so $P$ fuses into
  $(P W_{\text{up}},\; P W_{\text{gate}},\; W_{\text{down}} P^{\top})$ with
  **0.000 bpw metadata and 0.000 ns runtime** (Sec. 2.2).

### 1.4 Bok (1929): equivolumetric layer law

* **Biological content:** cortical layers keep (approximately) equal volume; where the sheet is
  stretched/curved, layer thickness thins so each layer preserves volume.
* **Stripped mechanism:** *equalize the weighted measure of each quantization cell* — the classical
  Zador–Gersho high-rate optimum $\rho(w) \propto p(w)^{d/(d+2)} \det(H(w))^{1/(d+2)}$: codebook
  "thickness" (cell spacing) thins exactly where local density × curvature weight is high
  (Sec. 2.5). This is `N0` classical companding; the cortical reading is a naming, not a mechanism.

### 1.5 Pang et al. (2023 *Nature*): Laplace–Beltrami geometric eigenmodes of folding

* **Biological content:** the pattern of cortical folds is largely determined by the domain's shape
  (its Laplace–Beltrami / geometry-informed eigenmodes).
* **Stripped mechanism (formulation only):** for a folded domain $\Omega$ with "exposed" boundary
  $\Gamma$, the boundary-coupled modes are governed by the **Steklov / Schur complement**
  $\Lambda_g$: the Dirichlet-to-Neumann map $S = L_{\Gamma\Gamma} - L_{\Gamma b} L_{bb}^{-1}
  L_{b\Gamma}$ of the bulk Laplacian. A gyrified domain has a different (empirically steeper)
  Steklov decay than a lissencephalic sphere; low-$|\Lambda_g|$ modes are candidate compressed
  bases. **Status: `N0` mathematics (Steklov theory is classical), `N0` biology (Pang et al.),
  application to quantization bases UNTESTED in Stage-1 and no novelty claim is made** (O6).

---

## 2. Stage-B: exact operators, theorems, obstructions

Notation: matrices over $\mathbb{Q}$ in the oracle (`fractions.Fraction`), over $\mathbb{R}$
(float64) in the benchmark. $P$ always a permutation matrix; $\phi$ elementwise;
$\odot$ elementwise product; $G$ = quantization group size (32/64); $b$ = bits.

### 2.1 O1 — Exact Cross-Layer Permutation Invariance  **[tag: `N0`, elementary]**

**Theorem (O1).** For any $W_1\in\mathbb{Q}^{m\times n}$, $W_2\in\mathbb{Q}^{p\times m}$, any
permutation matrix $P\in\{0,1\}^{m\times m}$, any elementwise $\phi:\mathbb{Q}\to\mathbb{Q}$, and
any $x\in\mathbb{Q}^n$:
$$(W_2 P^{\top})\,\phi(P W_1 x) \;=\; W_2\,\phi(W_1 x)\qquad\text{identically.}$$

*Proof.* $(PW_1x)_i = (W_1x)_{\pi(i)}$ and $\phi$ elementwise give
$\phi(PW_1x) = P\,\phi(W_1x)$; then $W_2P^{\top}P = W_2$. $\square$

**Corollaries (verified exactly in the oracle):**
* **GLU/SwiGLU streams:** $(Pa)\odot(Pb) = P(a\odot b)$, hence
  $W_{\text{down}}P^{\top}\big(\phi(PW_{\text{gate}}x)\odot(PW_{\text{up}}x)\big)
  = W_{\text{down}}\big(\phi(W_{\text{gate}}x)\odot W_{\text{up}}x\big)$.
* **Stacks + residual stream:** each hidden stream may carry an *independent* permutation;
  reference and permuted networks are identical outputs (verified for 2 stacked blocks with
  residual connections).
* **Zero overhead:** the fused matrices $P W_{\text{up}},\; P W_{\text{gate}},\;
  W_{\text{down}}P^{\top}$ are the same shapes/sizes as the originals. No permutation is stored,
  no op is added at runtime: `0.000 bpw`, `0.000 ns`. (Contrast: GPTQ `--act-order` column
  permutations of a single stored matrix must either store the index map or break contiguity.)

### 2.2 O2 — Zero-Overhead Cross-Layer Co-Activation "Tension Folding"  **[tag: `N1`-candidate as a whole; each ingredient `N0`]

**Operator.** Choose a hidden-channel permutation $\pi$ of the $d_{\text{ff}}$ stream minimizing
$$\mathcal{E}(\pi) \;=\; \alpha\,\underbrace{\sum_{b}\sum_{M}\Big(\sum_{i\in b} s^{M}_i\Big)
\max_{j\in b}\sigma^{M}_j{}^2}_{\mathcal{E}_{\text{quant}}:\ \text{exact diagonal output-MSE proxy}}
\;+\; \underbrace{\sum_{i,j} C_{ij}\, d_{\text{tile}}(\pi)}_{\mathcal{E}_{\text{wire}}:\ \text{Van Essen tension}}
\;+\; \gamma \sum_{b} \mathrm{Var}_{i\in b}(\log \sigma_i),$$
where $b$ ranges over contiguous groups of $G$ channels in the permuted order, $M \in$
{$W_{\text{up}},W_{\text{gate}},W_{\text{down}}$}, $\sigma^M_i$ = per-channel weight scale
(absmax), $s^M_i$ = per-channel output-sensitivity weights measured on calibration data
($s^{\text{up}}_i = \mathbb{E}[\phi(g_i)^2]\cdot\|W_{\text{down}}[:,i]\|^2$ etc.), and
$C_{ij} = \tfrac12(|\mathrm{corr}(a^{\text{up}}_i,a^{\text{up}}_j)| +
|\mathrm{corr}(a^{\text{gate}}_i,a^{\text{gate}}_j)|)$ is the **off-diagonal co-activation
covariance graph** with $d_{\text{tile}}(\pi) = 0$ if co-grouped else 1. Apply by fusing
$P$ into the three matrices (O1). **Solve** by spectral (Fiedler) initialization on $C$ plus
deterministic greedy local folding (all block-pair swaps, vectorized, converged) — seriation `N0`,
local search `N0`.

* $\mathcal{E}_{\text{quant}}$ is the exact first-order proxy of output MSE under diagonal-G
  error accumulation: $\mathbb{E}\|\delta y\|^2 \approx \sum_{M,b}\Delta_M(b)^2
  \sum_{i\in b} s^M_i /12$ with $\Delta_M(b)\propto \max_{j\in b}\sigma^M_j$ — this is the joint,
  fused, 3-matrix analogue of GPTQ's diagonal objective (`N0` ingredient).
* $\mathcal{E}_{\text{wire}} + \gamma$-term is the Van Essen tension (Sec. 1.3): strongly coupled,
  scale-similar channels land in the **same quantization group and same Block-Hadamard tile**.
* **Honest scope of the `N1` claim:** channel reordering for quantization is `N0`
  (GPTQ act-order); scale-homogeneous grouping is `N0` (Thm. O3, folklore in audio companding);
  spectral seriation is `N0`. The candidate is the *joint objective + zero-overhead fused
  application across a nonlinear (GLU) 3-matrix stream*. The empirical value of the
  co-activation term for plain output MSE is **uncertain a priori** — pre-registered sub-gate H1b
  reports it honestly either way.
* **Complementarity (not replacement):** permutations only *regroup*; they cannot shrink dynamic
  range like AWQ/SmoothQuant scalings, and they cannot rotate like QuaRot. They are, however, the
  only free lunch through $\phi$ (see Obstruction O-R below).

### 2.3 O3 — Exact Group-Scale Variance Inequality  **[tag: `N0`, classical]**

**Model.** Group $B$ of channels with scales $s_i>0$, symmetric $b$-bit uniform quantization with
per-group scale $\max_{j\in B}s_j$; per-weight MSE of channel $i\in B$:
$\;(\max_{j\in B}s_j)^2/(12\cdot 2^{2b})$.

**Theorem (O3).** For any partition $\{B_1,\dots,B_K\}$ of $\{1..N\}$:
1. **Cauchy–Schwarz / max–RMS bound:** $\;\sum_b |B_b|\,(\max_{j\in B_b}s_j)^2 \;\ge\;
   \sum_i s_i^2$, with equality iff every group is scale-uniform.
2. **Exchange lemma:** if $\max B \le \max A$... in short — *there exists an optimal partition
   whose groups are contiguous blocks of the sorted scale order*; consequently the optimal
   grouping cost is strictly below the ungrouped ($K{=}1$) cost and below any interleaved
   ("checkerboard") partition whenever scales are non-uniform.
3. **Sharpness:** if all $s_i$ are equal, *every* partition has identical cost — grouping gains
   vanish exactly iff scales are uniform.

All three are verified in the oracle **exhaustively over all set partitions**
($S(6,2),S(6,3),S(7,3),S(8,3),S(8,4)$) with exact rational arithmetic, including the
argmin-membership and equality-iff-uniform checks.

### 2.4 O4 — Discrete Biot Self-Avoidance & the Polymicrogyria Obstruction  **[tag: `N0` mathematics; `N1`-candidate packaging as a VQ design rule]**

**Construction (exact).** The *folded ribbon codebook* is the boustrophedon image of the index line:
$K$ parallel arms at fold spacing $\lambda$, $m$ codewords per arm at in-arm spacing $\Delta$,
arm $k$ traversed backwards for odd $k$; in 3D, sheets of 2D ribbons stacked at spacing
$\lambda_z$. All coordinates in $\mathbb{Q}$. Consecutive codewords are joined by segments — an
exact piecewise-linear folding map of $[0,L]$ into $\mathbb{Q}^2/\mathbb{Q}^3$.

**Theorem (O4-i, Capacity vs. Self-Avoidance).** Arms fit a fold-axis window of width $W_f$ iff
$(K-1)\lambda \le W_f$, i.e. $K \le \lfloor W_f/\lambda\rfloor + 1$; likewise
$m \le \lfloor W_a/\Delta\rfloor + 1$. Hence in a fixed box the folded family has exact integer
capacity $N_{\max}(\lambda,\Delta;W_f,W_a)$, and any $N > N_{\max}$ **forces**
$\lambda < \lambda_0$ or $\Delta < \lambda_0$ for any prescribed spacing floor $\lambda_0$:
capacity beyond the self-avoidance frontier can only be bought by violating the floor.
(Verified exactly, including an infeasibility-by-exhaustive-divisors check for $N_{\max}+1$.)

**Theorem (O4-ii, Self-avoidance / safety; sharp boundary).** Let the decoder be any
nearest-codeword map and let the adversarial noise be the *open* ball
$\{e : \|e\|_2 < \sigma_q\}$. If $\min(\lambda,\Delta) \ge 2\sigma_q$ then for every codeword
$c_i$ and every admissible $e$, the nearest codeword to $c_i+e$ is **uniquely** $c_i$:
worst-case inverse-index distortion $= 0$. (Proof: $\|c_i + e - c_j\|_2 \ge
\|c_i-c_j\|_2 - \|e\|_2 > \min(\lambda,\Delta) - \sigma_q \ge \sigma_q > \|e\|_2$.)
With the *closed* ball $\|e\|_2\le\sigma_q$, the boundary $\min(\lambda,\Delta) = 2\sigma_q$ is
**marginal**: an exact Voronoi-boundary tie exists, and under any fixed decoder tie-break an
adversarial instance jumps — safety requires the strict inequality in that model.

**Theorem (O4-iii, Polymicrogyria obstruction; constructive).** If $\lambda < 2\sigma_q$ (with
$\Delta \ge 2\sigma_q$ so the fault is isolated to fold aliasing), there is an explicit rational
perturbation with $\|e\|_2 < \sigma_q$ — namely $e = -(\tfrac{\lambda}{2}+\epsilon)\hat{n}$ across
adjacent arms, any $0<\epsilon<\sigma_q - \tfrac\lambda2$ — whose decode lands **strictly closer**
to a codeword on the adjacent arm, at index distance $2m-1-2j = O(L)$. Minimal exact example:
$K{=}2, m{=}2, \lambda{=}1, \sigma_q{=}1, e=(0,-\tfrac34)$: index $3\to0$, i.e. $N-1$. The jump
defeats *every* decoder tie-break rule (choose the true index on the side the rule does not
favor). Worst-case inverse-index distortion jumps discontinuously from $0$ to $\Theta(N)$ at the
threshold $\lambda^* = 2\sigma_q$ — the **discrete Biot wavelength**. This is the classical
minimum-distance/unique-decoding condition of coding theory; "polymicrogyria" is an honest
*re-naming*, not new mathematics. What is `N1`-candidate is its use as a quantitative design
rule for space-filling-curve VQ codebooks (Testbed B): *the noisy-channel optimum gyrification is
capped at $\mathrm{GI}=1$*, excess folding being unusable capacity.

### 2.5 O5 — Bok/Zador Equivolumetric Curvature-Coupled Companding  **[tag: `N0`, classical]**

**Operator.** Given data density $p(w)$ and pointwise distortion weight $H(w)\succ 0$ (local
Hessian/Fisher curvature of the downstream loss), allocate codebook density
$$\rho(w) \;\propto\; p(w)^{d/(d+2)}\,\det H(w)^{1/(d+2)},$$
i.e. warp coordinates by the $\rho$-measure CDF, place a uniform lattice, unwarp ("each cell
carries equal $\rho$-volume" — the equivolumetric/Bok reading; cell thickness
$\propto \rho^{-1/d}$). This is the Zador–Gersho high-rate optimum for locally quadratic weighted
distortion $\mathbb{E}[(w-\hat w)^\top H(w)(w-\hat w)]$ — **`N0`**. Stage-1 tests it against uniform
grids and $H$-blind Lloyd–Max (Testbed C) with an $H$-metric Lloyd ceiling reported for honesty.

### 2.6 O6 — Steklov/Schur Folded-Basis Operator  **[tag: `N0`, formulation only, UNTESTED]**

For a folded domain $\Omega$ with exposed boundary $\Gamma$, the Schur complement of the bulk
Laplacian onto the boundary, $S = L_{\Gamma\Gamma} - L_{\Gamma b}L_{bb}^{-1}L_{b\Gamma}$, is the
Steklov (Dirichlet-to-Neumann) operator with spectrum $\{\Lambda_g\}$. Hypothesis (untested here):
gyrified domains have Steklov decay suited to low-frequency boundary-basis compression vs.
lissencephalic (sphere/Hadamard) domains. **Stage-1 does not test O6 and claims nothing for it.**

---

## 3. Honest prior-art separation (the `N0` audit)

| Prior art | What it is | Exact differences vs. our operators | Tag |
|---|---|---|---|
| **GPTQ `--act-order`** (Frantar et al. 2023) | Single-matrix column permutation by descending *diagonal* Hessian; when applied to stored weights it needs stored permutation indices or breaks contiguous group fusion. | O2 permutes the **hidden-channel stream jointly fused through the GLU into 3 matrices** (Thm. O1 ⇒ 0 stored indices), uses **off-diagonal co-activation + variance homogeneity + sensitivity weighting** jointly; ordering objective is the joint 3-matrix MSE proxy, not one matrix's diagonal. Channel reordering per se is `N0`. | ingredient `N0`; joint fused operator `N1`-candidate |
| **AWQ / SmoothQuant** (Lin 2023 / Xiao 2023) | Diagonal per-channel *scaling* to migrate outliers; scales must be stored (nonzero bpw) or applied to activations. | O2 is orthogonal (a permutation): exactly zero drift, zero metadata; but it cannot shrink dynamic range — it is **complementary**, and we say so. | `N0` baselines; complementarity explicit |
| **QuaRot / SpinQuant / QuIP#** (Ashkboos 2024 / Liu 2024 / Tseng 2024) | Global or block **rotations** (Hadamard or learned) to make weights isotropic; fusable between two *linear* layers; on the residual stream they cost a runtime rotation or a prior-layer fusion. | **Obstruction O-R:** rotations do *not* commute through elementwise nonlinearities; inside a GLU block only permutations do (Thm. O1). Hence Van Essen permutations are the *maximal free* cross-layer group action, while Hadamard arms in our benchmark pay the standard QuaRot convention. "Lissencephalic isotropic smooth sphere" = the Hadamard/uniform-grid baseline. | `N0` baselines; O-R is the honest structural separator |
| **Space-filling-curve VQ, Peano/Hilbert codebooks, Kohonen SOM** | 1D index structure folded through a region; neighborhood-preserving vector quantization. | Our O4 states the exact aliasing threshold $\lambda^* = 2\sigma_q$ (classical unique decoding) and the capacity frontier; the *packaging as a GI design rule for codebook folding under noise* is the `N1`-candidate. The curve-VQ idea itself is `N0`. | core `N0`; design-rule packaging `N1`-candidate |
| **Zador–Gersho companding, Lloyd–Max** | High-rate optimal density $\rho\propto p^{d/(d+2)}$ (and weighted variants in Gersho–Gray); Lloyd iteration. | O5 is a direct classical instance with $\det H^{1/(d+2)}$ weighting; we label it `N0` and bench it against its own `N0` ceilings (isotropic Lloyd, H-metric Lloyd). | `N0` |
| **Mota & Herculano-Houzel 2015; Tallinen–Mahadevan 2014/2016; Van Essen 1997; Bok 1929; Pang et al. 2023** | Biology/mechanics papers. | Stripped to mechanisms in Sec. 1 with explicit no-exponent-import statements. No biological result is claimed, proven, or smuggled. | source papers `N0` |

**Novelty summary (post-Stage-1, honest):** `N0` unless a Stage-2 full literature sweep proves
otherwise: O1, O3, O4's mathematics, O5, O6's mathematics. `N1`-candidates (unverified, narrowed
by Stage-1's own results): **O4 as a GI design rule for folded VQ under noise** (Stage-1 verdict:
PASS — the safe/unsafe threshold is empirically sharp at GI=1 exactly as Theorem O4 predicts).
O2's fusion mechanism is exact and free (Thm. O1, `N0` math), but Stage-1 falsified its composite
objective's *plain-MSE* value on scale-heterogeneous MLP streams (obstruction O-C: it degenerates
to the `N0` O3 sorting, co-activation term inactive) — so O2 is retained only as a *negative*
result with its zero-overhead fusion accounting, not as an empirical win. O5 is falsified at
2.0 bpw (obstruction O-Z: high-rate theory at low rate). `N2`: nothing claimed in Stage 1.

---

## 4. Obstructions & honest failure modes

* **O-R (rotation vs. nonlinearity):** orthogonal $Q\notin$ Perm does **not** satisfy
  $W_2Q^\top\phi(QW_1x)=W_2\phi(W_1x)$ — verified exactly in the oracle's R5 controls. Every
  "Hadamard/SpinQuant-style" transform inside a GLU block must pay runtime or prior-layer fusion;
  only permutations are free. This is the precise sense in which the Van Essen operator has
  `0.000 ns` runtime.
* **O-P (polymicrogyria):** fold spacing below $2\sigma_q$ collapses index-space Lipschitz
  stability from $O(1)$ to $O(N)$ (Thm. O4-iii). Capacity beyond the packing frontier can *only*
  be purchased by violating this floor (Thm. O4-i) — "more folding" is not free capacity under noise.
* **O-G (grouping gains vanish):** iff scales are uniform, every partition is optimal (Thm. O3-3).
  On isotropized (Hadamard-rotated) weight blocks the O2 increment is expected to shrink —
  pre-registered, measured, reported.
* **O-C (lexicographic domination of scale homogeneity — found empirically in Stage-1):** on
  heavy-tailed channel-scale distributions the log-scale-variance term of $\mathcal{E}(\pi)$ is
  lexicographically dominant: the greedy local search converges to the scale-sorted (O3) order
  and the co-activation wiring term is structurally inactive (any cross-block move explodes the
  within-group log-scale variance). Stage-1 Testbed A measured exactly this: the Van Essen
  composite ties the pure magnitude-sorting N0 baseline; the wiring term contributes
  $\approx$ 0 dB (sub-gate H1b honest negative). The co-activation term could only become
  active where scale homogeneity is already near-optimal — an explicit narrow regime, not
  demonstrated.
* **O-K (strong classical baselines):** PCA-whitened grids and k-means (Lloyd) are legitimate
  `N0` ceilings for Testbed B clean SQNR (k-means indeed wins clean SQNR there; the folded
  codebook's value is the index structure and noise-capped gyrification, not raw covering).
* **O-Z (high-rate theory at low rate — found empirically in Stage-1):** the Zador–Gersho
  density $p^{d/(d+2)}\det H^{1/(d+2)}$ is a HIGH-rate asymptotic. At the Stage-1 rate point
  (4 levels/axis = 2.0 bpw) its $\det H^{1/(d+2)}$ curvature response is too weak and its
  $p^{d/(d+2)}$ tail-flattening over-allocates to sparse regions, so the analytic equivolumetric
  allocation LOSES to plain per-axis scalar Lloyd–Max (H-blind, `N0`) on the $H$-weighted
  distortion in both $d{=}2$ and $d{=}4$. Testbed C therefore falsifies O5 at low rate; a
  Stage-2 retest at higher rates is the honest follow-up, not a repair of Stage-1.

---

## 5. Stage-1 testbeds & pre-registered kill gates

**Testbed A** (Transformer MLP pair, $d_{\text{model}}{=}512$, $d_{\text{ff}}{=}1024$, block-correlated
heavy-tailed outliers + coupled functional sub-networks, scrambled channel order, $G{=}64$,
rate points = ternary 1.58 / midrise 4-level 2.0 / midrise 8-level 3.0 bpw, seeds 0–4,
disjoint $X_{\text{cal}}/X_{\text{test}}$). Arms: `rtn`, `bh` (block-Hadamard = lissencephalic),
`bh_randperm` (matched null), `actorder`, `actorder_bh`, `magorder_bh`,
`vanessen_so_bh` (scale-variance only), **`vanessen_bh`** (spec-faithful operator:
Van Essen wiring + log-scale variance, nothing else), `vanessen_sens_bh` (ablation adding a
sensitivity-weighted group-cost term). All arms matched effective bpw (48 fp16 group scales
per arm; permutation overhead 0.000 bpw by Theorem O1). Codebook convention: midrise codebooks
(2.0/3.0) carry no zero level — a true property, identical across arms within each rate point;
gates never compare across rate points.

* **Gate H1:** over 15 (seed × rate) cells, `vanessen_bh` must beat the best of the `N0`
  baselines {rtn, bh, bh_randperm, actorder, actorder_bh, magorder_bh} in ≥ 12 cells with mean
  SQNR margin ≥ 0.15 dB → `PASS`; ≥ 8 cells and non-negative mean → `PARTIAL`; else `FALSIFIED`.
* **Sub-gate H1b (co-activation increment):** mean(`vanessen_bh` − `vanessen_so_bh`) ≥ 0.05 dB and
  ≥ 8/15 cell wins → "co-activation term confirmed"; otherwise an honest
  "no measurable plain-MSE gain from the wiring term" is reported.

**Testbed B** (folded serpentine VQ on anisotropic heavy-tailed manifolds; 2D @ 16 codewords and
4D @ 256 codewords = 2.0 bpw/dim; GI $= 2\sigma_q/\lambda_{\min}$ swept across allocations;
baselines: isotropic cube grid, PCA-whitened cube, k-means (Lloyd) — all matched $N$).
Two noise models at scale $\sigma_q$: the **adversarial ball** (uniform in the
$\sigma_q$-ball — the exact model of Theorem O4) and the user-specified Gaussian
$\mathcal{N}(0,\sigma_q^2 I)$ overlay. Gated metric = **codebook-image stability**
(perturb *codewords*: the inverse-map Lipschitz setting of the obstruction); data-point decode
churn (points near Voronoi boundaries flip under any noise at any GI) is reported as overlay only.

* **Gate H2:** (i) over folded configs with GI ≤ 1.0: max codebook-image ball jump < 1% and
  max far-jump (|Δidx| ≥ 3) < 0.5%; (ii) over configs with GI ≥ 1.3: min ball jump > 2%, and the
  $O(L)$ cross-arm far-jump signature exists somewhere beyond GI > 1.0; (iii) the noisy-SQNR
  argmax over the folded sweep sits at GI ≤ 1.0 under BOTH noise models, in both dims.
  All three → `PASS`; (i)+(ii) only → `PARTIAL`; (i) or (ii) failing → `FALSIFIED`.
  Exploratory honesty rows: the spatial-SQNR "U-curve" (its over-folded limb is dominated by
  along-arm capacity starvation at 2.0 bpw), and whitened-cube / k-means deltas (`N0`-strong
  baselines the folded codebook is NOT expected to beat on clean SQNR).

**Testbed C** (Bok companding, $d{=}2$ and $d{=}4$, matched 2.0 bpw, anisotropic mixture
$p(w)$, curvature hotspot $H(w)$). uniform grid / scalar Lloyd–Max / Bok companding share the
SAME $L^d$ product-codebook family (matched structure); Bok = two-stage classical companding
(equal-$\rho$ partition + within-cell centroids); free k-means (unconstrained VQ, a stronger
family) is a reference row only.

* **Gate H3:** companding's mean $H$-weighted distortion strictly below the uniform grid **and**
  below the same-family scalar Lloyd–Max in both dims → `PASS`; one dim → `PARTIAL`; else
  `FALSIFIED`. The $H$-metric Lloyd ceiling is reported alongside (how much of any gain is mere
  $H$-awareness vs the analytic equivolumetric allocation).

**Overall Stage-1 verdict:** `PASS` iff H1, H2, H3 all `PASS`; otherwise the honest weaker label.
All gates are evaluated by code, in-sample never used for verdicts (out-of-sample $X_{\text{test}}$
only), and any arm that matches `N0` is reported as such.
