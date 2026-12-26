## Compact Executive Receipt (<=35 lines)

**Wave 3E · 11 December 2026 · Read-only forensic audit · GitHub snapshot 23:44 UTC**

| PR | Exact head SHA | Main theorem / operator | Verdict | Key catch |
|---|---|---|---|---|
| [incentre-lattices#117](https://github.com/Foundation-0/incentre-lattices/pull/117) | `2425547ae2f45db45ceb5a89c5af696662f46bc9` | Nine-bar FCC split, \(K/(E\rho)=1/9\), exact weighted-variance loss | **MINOR_POLISH** | README:27 omits an essential optimum hypothesis. Exact counterexample below. CI green, dossier outside registry. |
| [gravity#33](https://github.com/Foundation-0/gravity/pull/33) | `0e4a574fad216780d594db81d335c71e6a6ecffc` | Monotone concave shell feasibility in \((r^3,r^2H)\), calibration and speed separation | **NEEDS_FIX** | Rounded published decision thresholds can reject a true hypothesis. Explicit numerical witness below. No observed CI run. |
| [rigid-realizations#23](https://github.com/Foundation-0/rigid-realizations/pull/23) | `6306788b5930a346b1f88d559cccefb71f180150` | \(R(5+4k+5j+r)\ge4\cdot64^k144^j2^r\), simultaneous regular real extensions | **MINOR_POLISH** | Uniform rounding estimate needs its actual scale restriction. All tested certificates survive. No observed CI run. |

**Independent verification**

- 64 changed files, 21,034 additions, 2 deletions. Complete diff inventory reconciled against pinned GitHub comparisons.
- 20 Python files, 2,833 lines, **0 bare assertions**, 0 detected credential patterns, 0 home paths, 0 requested internal-ID patterns.
- All three PRs contain **zero new Lean or C11 files**. Their written proofs and Python certificates carry different assurance from the five local Lean receipts.
- #117 independently matched 20/20 hashes, 144/144 tensor entries, both acoustic coefficient tables and both equal-area endpoint signs.
- #33 independently matched 22/22 hashes, both search sweeps, four overlap witnesses and 24/24 gas-map variants.
- #23 independently checked 744 finite certificate boxes, 128 uniform boxes, the original 132 placements and ten stress completions.

**Top Law-5 braids**

1. **TRANSFER_PASS — Exact missing-edge recovery and rigidity.** Both #117 and #23 contain \(K_5-e\). With pinned-face Gram matrix \(G\), the missing squared distance satisfies \((D-\mu)^2=4h_1^2h_2^2\). The two instances give \(\{0,2\}\) and \(\{17,41\}\). CAD, causal Gram polarization and Verge-Phys agree exactly.
2. **TRANSFER_PASS — Shell obstruction and Dirichlet elimination.** For \(a=X_2-X_1,\ b=X_3-X_2,\ L=bY_1-(a+b)Y_2+aY_3\), the exact variance is \(L^2/[ab(a+b)]\), CAD gives \(L=-C\Delta\), and the balanced interval probe gives \(\Delta_{13}=4(a+b)L\).
3. **NO_TRANSFER** from null probes to causal inversion, from an SPD requirement to physical shell concavity, or from local infinitesimal rigidity to global uniqueness.

**Recommended merge sequence:** #117 after hypothesis clarification → #23 after scale clarification and mathematical review → #33 after conservative decision-bound corrections.

**Highest-EV follow-up:** formalize a shared `SimplexCompletion` Lean module covering the two missing-edge branches, regularity determinant and the exact edge-split Jacobian multiplier. Second priority is a constructive rational shell-envelope tolerance certificate.

**Execution boundary:** no repository writes, PR comments, pushes, merges, Lean builds, GPU work or lock acquisition. The sandbox blocked `gh` networking. The read-only GitHub connector supplied the equivalent PR, diff, commit, file and Actions records.

---

# 1. Evidence, methodology and assurance boundary

## 1.1 Pinned review population

All three PRs were open, non-draft, authored by `ahrazzle`, and reported mergeable by GitHub at the final metadata check.

| Repository | Base SHA | Head branch | Commits | Files | Additions / deletions |
|---|---|---|---:|---:|---:|
| incentre-lattices | `9701e93a83e7f806b07b7370298e249c8ed8343c` | `investigation/bulk-shear` | 3 | 21 | +2,792 / −0 |
| gravity | `b31ddf67cbd3e88fdae4845d708fa792b379be1e` | `astra63/rising-baryon-null` | 10 | 23 | +16,643 / −0 |
| rigid-realizations | `1fedb11997c5ea7ce2df17a2fad9e4c40f7266a2` | `research/tetrahedral-chain` | 1 | 20 | +1,599 / −2 |

The retrieved unified diffs and GitHub commit comparisons agreed on every changed filename and addition count. Gravity's compressed FITS image was retrieved separately at its pinned SHA, decompressed in memory and checked.

The GitHub CLI initially failed to connect to `api.github.com`. The environment rejected the network approval request. I continued through the connected, authenticated GitHub read API using the `ahrazzle` account.

No submitted PR program was executed. Independent arithmetic was performed in memory against the submitted data, with separate implementations of the relevant mathematical checks. Small inspected local exact-oracle functions were also exercised directly for the braiding pass.

## 1.2 CI and proof-assurance matrix

| Check | #117 | #33 | #23 |
|---|---|---|---|
| GitHub Actions on PR head | **SUCCESS** | No runs observed | No runs observed |
| Legacy commit statuses | Empty | Empty | Empty |
| New Lean declarations | 0 | 0 | 0 |
| New C/C11 files | 0 | 0 | 0 |
| Python source files | 6 | 7 | 7 |
| Bare Python `assert` AST nodes | 0 | 0 | 0 |
| Exact independent computational evidence | Strong | Mixed precision | Strong |
| All three isolated R4 modes demonstrated upstream | No | No | No |
| Exhaustive refusal-site R5 mutation demonstrated | No | No | No |
| Human mathematical sign-off | Pending | Pending | Pending |

For #117, [Actions run 48897482738](https://github.com/Foundation-0/incentre-lattices/actions/runs/48897482738) completed successfully on Python 3.11, 3.12 and 3.13. The job steps included commitment checks, pinned dependencies, registered verifiers, regeneration and repository cleanliness. Inspection of the 3.11 job log and `Makefile:19–27` confirms the new dossier is outside `make verify`.

For #33 and #23, both push and pull-request workflow queries on the reviewed heads returned empty lists. The pull-request merge-ref queries were also empty. Empty CI evidence carries no passing or failing conclusion.

## 1.3 Gate interpretation

I used the local `expedition/publish/aletheia/spec/LAWS_AND_GATES.md:14–16,70–71` definitions.

- **R4** requires optimizer and warning parity across all three isolated Python modes.
- **R5** requires refusal-site mutation isolation, including detection of deleted or inverted guards.
- **N0** covers prior mathematics and established techniques.
- **N1** covers demonstrated synthesis, constructions, implementations and formalizations within the reviewed evidence.
- **N2** would require a substantially stronger priority and literature comparison than this audit establishes.

The merge verdicts assess suitability for each repository's stated research scope. None of the three receives an unconditional Aletheia `VERIFIED` designation.

---

# 2. Foundation-0/incentre-lattices#117

## 2.1 Identity and principal result

**Exact title:** `Check bulk equality and relaxed shear in a nine-bar FCC cell`

**Head:** `2425547ae2f45db45ceb5a89c5af696662f46bc9`

[PR](https://github.com/Foundation-0/incentre-lattices/pull/117) · [Pinned dossier](https://github.com/Foundation-0/incentre-lattices/tree/2425547ae2f45db45ceb5a89c5af696662f46bc9/results/bulk-shear) · [Pinned proof](https://github.com/Foundation-0/incentre-lattices/blob/2425547ae2f45db45ceb5a89c5af696662f46bc9/results/bulk-shear/PROOF.md)

All file references in this section are relative to `results/bulk-shear/`.

### Complete changed-file inventory

| Files | Added lines |
|---|---:|
| `ACOUSTIC.md`, `CHECKPOINT.md`, `PROOF.md`, `README.md`, `SOURCES.md` | 124, 7, 279, 83, 29 |
| `SHA256SUMS`, `requirements.txt` | 20, 3 |
| `acoustic.py`, `bulk_shear_check.py`, `dual.py`, `equal_area.py`, `primal.py`, `replay_sources.py` | 123, 156, 256, 126, 197, 87 |
| `cell.html`, `cells.json` | 202, 994 |
| `evidence/acoustic.txt`, `evidence/dock8.json`, `evidence/dual.txt` | 6, 23, 31 |
| `evidence/equal_area.txt`, `evidence/sources.txt`, `evidence/verify.txt` | 12, 12, 22 |

## 2.2 Exact mathematical statements

The following equation blocks reproduce the submitted mathematical expressions.

**`PROOF.md:18–21` — relaxed energy**

\[
\frac12 D:C:D=\frac{E}{2V}\min_u\sum_e k_e
\left(n_e\cdot(D r_e+u_j-u_i)\right)^2 .
\]

**`PROOF.md:35–45` — dual projection and rank**

\[
\frac{C_{\rm eng}}{E\rho}=\frac1W
(SF)^T(SD_v^{-1}S^T)^{-1}(SF),\qquad
\operatorname{rank}C=\operatorname{rank}(SF)
=\operatorname{rank}[R\ F]-\operatorname{rank}R .
\]

\[
m\ge dN-d+d(d+1)/2,\qquad m\ge 3N+3\quad(d=3).
\]

**`PROOF.md:78–81` — local replacement**

\[
k_{Pi}=H\lambda_i,\qquad
k'_{ij}=k_{ij}-H\lambda_i\lambda_j,\qquad
h_{ij}=H\lambda_i\lambda_j L_{ij}^2 .
\]

**`PROOF.md:88–90` — material and fabric**

\[
\sum_i H\lambda_i(b_i-P)(b_i-P)^T
=\sum_{i<j} H\lambda_i\lambda_j(b_i-b_j)(b_i-b_j)^T .
\]

**`PROOF.md:97–105` — compatibility and exact energy loss**

\[
\sum_i k_{Pi}L_{Pi}^2 d_{Pi}=\sum_{i<j}h_{ij}d_{ij}.
\]

\[
\mathcal Q_{\rm old}-\min_{u_P}\mathcal Q_{\rm new}
=\sum_{i<j}h_{ij}|d_{ij}-\bar d|^2 .
\]

**`PROOF.md:143–151` — exact engineering tensor**

\[
\frac{C_{\rm eng}}{E\rho}=\frac1{312}
\begin{pmatrix}
42&31&31&-6&0&0\\
31&43&30&3&0&0\\
31&30&43&3&0&0\\
-6&3&3&12&0&0\\
0&0&0&0&13&0\\
0&0&0&0&0&13
\end{pmatrix}.
\]

**`PROOF.md:157–167` — condensed operator and spectrum**

\[
J=I-\operatorname{diag}(a)+aa^T/\sum_i a_i,\qquad
C_{\rm eng}/(E\rho)=T^TJT/6.
\]

\[
\left\{\frac{35-\sqrt{601}}{624},\ \frac1{24},\ \frac1{12},\
\frac1{12},\ \frac{35+\sqrt{601}}{624}\right\}.
\]

Consequently,

\[
\boxed{\frac K{E\rho}=\frac19,\qquad
\frac{G_{\min}}{E\rho}=\frac{35-\sqrt{601}}{1248}.}
\]

The factor of two between the weakest Kelvin eigenvalue and the weakest normalized shear modulus is correct.

## 2.3 Mathematical forensic review

| File and lines | Assessment |
|---|---|
| `PROOF.md:7–31` | The constitutive model and normalization are explicit. The prescribed-dilation bound follows by evaluating the affine trial. Stationarity characterizes equality because the energy is convex quadratic. The pressure-modulus statement properly requires positive definiteness. |
| `PROOF.md:33–48` | Correct rank-nullity argument. The nine-bar minimum requires the fixed-period translation-only kernel and full elastic rank. The text explicitly distinguishes pure deviatoric positivity from full stiffness. |
| `PROOF.md:52–72` | The baseline bulk-gap factorization is consistent. The crossing-orbit obstruction follows from \(u_i=-Dp_i\). Interior reweighting cannot create missing crossing-strain directions. |
| `PROOF.md:76–93` | The barycentric covariance identity is exact. Its trace preserves the material budget. Unique minimization of \(k_{ij}/(\lambda_i\lambda_j)\) ensures exactly one removed edge. |
| `PROOF.md:95–112` | The four arm rows have a three-dimensional displacement image and exactly one compatibility relation. Weighted least squares therefore gives one common relaxed strain. The complex-amplitude version follows by Hermitian norm minimization. |
| `PROOF.md:116–124` | The complete multipartite phase-partition argument handles the entire Bloch torus. The 14 nonconstant partitions establish a finite exhaustive combinatorial reduction. |
| `PROOF.md:126–170` | Geometry, material weights, condensed operator, engineering/Kelvin conversion and spectrum agree with independent arithmetic. |
| `PROOF.md:172–174` | The nested construction gives \(3N+3\) for each finite \(N\). No uniform modulus or minimum feature-size result follows as \(N\) increases. The proof observes that boundary. |
| `PROOF.md:176–195` | The arm-ratio optimum is valid under bulk equality, hydrostatic decoupling, fixed support and the specified material budget. Its monotonicity proof is a weighted-variance minimization argument. |
| `PROOF.md:199–222` | Equal-area existence follows from monotonicity, continuity and endpoint signs. The numerical eigenvalue estimate is correctly separated from the exact existence argument. |
| `PROOF.md:226–238` | The sign-character expansion of the BCCxyz weights is exhaustive under the stated balance constraints. The stated isotropic example and all-wave argument are consistent. |
| `PROOF.md:242–275` | The degree-four self-stress class reduction and trace penalty are sound. The sharpness example respects the material weighting and the claimed scope. |
| `PROOF.md:277–279` | Appropriate exclusions of nonlinear stability, physical performance and uniform acoustic gaps. |
| `ACOUSTIC.md:51–110` | Correct corner-wave upper bound, Schur reduction and polynomial positivity certificate. Permutation symmetry supplies the other principal minors. Continuity covers the tangent-coordinate boundary. |

### Finding IL-1 — Essential hypothesis omitted from the summary

**Severity:** medium mathematical scope issue.  
**Locations:** `README.md:27` versus `PROOF.md:178–185`.

The README states:

> Among one-split cells with this fixed FCC support, hydrostatic decoupling and at most a 2-to-1 **arm spring** ratio, the displayed cell maximizes the relaxed tensor in quadratic-form order.

The full argument additionally requires **bulk equality**. This condition is essential if “one-split” is understood as the graph support and a freely positioned interior pin.

An exact counterexample uses the same nine-bar support and

\[
\lambda=(1,1,3,3)/8,\qquad
P=(3/4,1/2,1/2),
\]

\[
k_{\rm arms}=(1,1,2,2),\qquad
k'_{01}=\frac{88}{115},\qquad
k'_{\rm mixed}=\frac{66}{115},
\]

with edge 23 omitted. All weights may be rescaled to the same budget.

Independent rational elimination gives

\[
\frac{C:I}{E\rho}=\frac{352}{1073}I,\qquad
\frac{9K}{E\rho}=\frac{1056}{1073}<1,
\]

while

\[
\frac{C_{66}}{E\rho}
=\frac{176}{3219}>\frac1{24}.
\]

The alternative has hydrostatic decoupling and the permitted arm ratio. It improves a shear component by sacrificing bulk equality. This contradicts the broader reading of the summary.

The full theorem at `PROOF.md:178–195` survives.

**Recommended correction**

Explicitly insert “attaining the affine bulk bound” into `README.md:27`, retaining fixed material budget and hydrostatic decoupling.

### Finding IL-2 — CI coverage boundary

**Severity:** low engineering assurance issue.  
**Locations:** `README.md:30–44`, `bulk_shear_check.py:128–156`, repository `Makefile:19–27`.

The successful GitHub workflow does not run the newly submitted algebraic dossier. The README acknowledges this accurately.

A standalone optional CI job covering the computational dossier would improve future regression protection without changing the registered results or commitment.

## 2.4 Code, oracle and mutation review

| File and lines | Audit result |
|---|---|
| `primal.py:44–82` | Exact recursive generation with bar-count and positivity checks. |
| `primal.py:107–134` | Checks periods, site duplication, gains, incidence, reversed bars and positive lengths. Exact displacement and engineering rows. |
| `primal.py:137–164` | Correct translation gauge, invertible internal normal block, stationarity, hydrostatic decoupling and principal-minor tests. |
| `primal.py:167–190` | Correct exact case-specific spectrum and budget checks. |
| `dual.py:38–82` | Independent Fraction-based elimination and LDL-style positive pivots. No shared primal matrix builder. |
| `dual.py:92–164` | Separately reconstructed Cartesian examples with period-membership checks. |
| `dual.py:165–190` | Correct self-stress projection, rank, solve residual and hydrostatic checks. |
| `dual.py:221–249` | Four defect classes with diagnostic-specific rejection. |
| `bulk_shear_check.py:44–93` | Full 15-column local construction, compatibility, Schur complement, all phase partitions and six recursive examples. |
| `bulk_shear_check.py:96–125` | Three independent tensor comparisons, nine single-orbit deletions, mixed zero mode and doubled-gain Bloch counterexample. |
| `bulk_shear_check.py:128–148` | Stronger than an exit-code-only test. Each negative subprocess must produce the intended diagnostic in normal and optimized mode. |
| `equal_area.py:26–65` | Exact integer-square-root brackets and rational signs. |
| `equal_area.py:68–115` | Float64 least-squares calculation with \(10^{-12}\) cutoffs. Acceptable within its explicitly numerical scope. |
| `acoustic.py:20–44,68–109` | Integer polynomial coefficients reduced in \(\mathbb Z[\sqrt D]\). The overclaim control checks the corner determinant. |
| `replay_sources.py:15–38,42–79` | Selected-source blob pinning and external numerical comparison at \(10^{-11}\). Optional replay invokes existing `make` targets and should remain isolated. |
| `cell.html:115–141,145–200` | Self-contained illustrative calculation. The hardcoded tensor and corrector match the dossier. Float display checks contribute no proof assurance. |

### Independent arithmetic

The separate rational calculation reproduced the normalized stiffness of all four serialized examples, including the octet reference.

| Case | Independent result |
|---|---|
| Nine-bar FCC | 36/36 tensor entries, budget and corrector stationarity |
| BCCxyz | 36/36 tensor entries, budget and corrector stationarity |
| FCC with two tetrahedral stars | 36/36 tensor entries, budget and corrector stationarity |
| Octet | 36/36 tensor entries and budget |
| Equal-area root | Both endpoint signs verified using independent reciprocal-square-root intervals |
| Acoustic \(D=2\) | Positive coefficient counts \((24,115,321)\), zero negative coefficients |
| Acoustic \(D=3\) | Positive coefficient counts \((24,206,1706)\), zero negative coefficients |

The exact acoustic reconstruction used a separate sparse-polynomial calculation, including the off-diagonal simplification

\[
(B^2)_{ij}=b_i b_j(b_k^2-2),\qquad i\ne j.
\]

The reported Fibral numerical comparison at revision `95908460d17eac0d81bc9c0b877593303971fe70` remains a submitted replay claim. Its external solver was not executed here.

### R4/R5 disposition

- **R4 partial:** zero bare assertions. The recorded normal and optimized controls agree. The complete three-mode isolated matrix remains undocumented. `bulk_shear_check.py:9–11` also uses sibling imports, requiring an explicit isolated-mode import strategy for a strict `-I` gate.
- **R5 partial:** five named subprocess defects in two interpreter modes, a separate acoustic overclaim and meaningful geometric negative controls. No exhaustive mutation result for all refusal branches.
- **Lean:** no new declarations, axioms, `sorry`, `native_decide`, unused `Prop` binders or kernel checking.
- **C11:** no implementation or compiler verification claim.

## 2.5 Law-4 assessment

The classical components have substantial prior support, including [Durand's bulk-modulus optimization](https://arxiv.org/pdf/nlin/0504011), [Norris's elasticity of periodic networks](https://arxiv.org/pdf/1409.1848) and established edge-splitting and self-stress techniques documented in `SOURCES.md:15–23`.

| Claim | Classification |
|---|---|
| Bulk bound and dilation equilibrium | N0 |
| Octet coexistence of bulk equality and positive shear | N0 |
| Generic rigidity-preserving edge split | N0 |
| Explicit nine-bar material-preserving construction and exact loss calculation | N1 |
| Recursive minimum-count family and conditional tensor optimum | N1 candidate |
| Equal-area realization and acoustic optimizer | N1 candidate |
| Literature-first or patent-level originality | Unestablished |

`SOURCES.md:25–29` appropriately records incomplete search coverage.

**Verdict — `MINOR_POLISH`.** The core mathematical construction survives. Fix the summary's hypothesis boundary before merging.

---

# 3. Foundation-0/gravity#33

## 3.1 Identity and inventory

**Exact title:** `Test the local Wave 3 law against spherical halo shell densities`

**Head:** `0e4a574fad216780d594db81d335c71e6a6ecffc`

[PR](https://github.com/Foundation-0/gravity/pull/33) · [Pinned dossier](https://github.com/Foundation-0/gravity/tree/0e4a574fad216780d594db81d335c71e6a6ecffc/research/astra63-shell-null) · [Pinned derivation](https://github.com/Foundation-0/gravity/blob/0e4a574fad216780d594db81d335c71e6a6ecffc/research/astra63-shell-null/METHOD.md)

All file references in this section are relative to `research/astra63-shell-null/`.

| Files | Added lines |
|---|---:|
| `.gitattributes`, `EXTENSION.md`, `LOCK.md`, `MAP_LOCK.md` | 1, 18, 84, 24 |
| `METHOD.md`, `README.md`, `REPRODUCE.md`, `SHA256SUMS` | 282, 145, 167, 22 |
| `data/MassModels_Lelli2016c.mrt`, `data/SPARC_Lelli2016c.mrt` | 3,416, 273 |
| `data/NGC1003-HR_coldens.fits.gz` | Binary, 59,404 bytes |
| `decide.py`, `diagnostics.py`, `gasmap.py`, `overlap.py`, `score.py`, `shell.py`, `verify.py` | 36, 74, 88, 153, 56, 245, 167 |
| `design.json`, `diagnostics.json`, `gasmap.json`, `overlap.json`, `scores.json` | 10,062, 224, 509, 324, 273 |

## 3.2 Exact mathematical statements

**`METHOD.md:22–24` — pointwise interpolation**

\[
p=d/(1+d),\quad u=(b/a_0)^p,\quad
F(b)=b/(1-e^{-u}),\qquad H_W=F(b)-b=b/(e^u-1).
\]

**`METHOD.md:54–60` — discrete characterization**

> A spherical monotone density produces the samples **if and only if** the successive slopes \((y_i-y_{i-1})/(x_i-x_{i-1})\) are nonnegative and nonincreasing.

The submitted variables are \(x_i=r_i^3\) and \(y_i=r_i^2H_i\), with the origin included.

**`METHOD.md:67–73` — pair and triple contrasts**

\[
(r_1/r_2)^2H_1-H_2\le0,\qquad H_2-(r_2/r_1)H_1\le0,
\]

\[
(1-w)(r_1/r_2)^2H_1-H_2+w(r_3/r_2)^2H_3\le0,\quad
w=\frac{r_2^3-r_1^3}{r_3^3-r_1^3}.
\]

**`METHOD.md:130–133` — distance to the halo inequality**

\[
P(t)=\sum_{a_i>0} a_i[(V_i-t)_+]^2+
       \sum_{a_i<0}a_i(V_i+t)^2 \le U .
\]

**`METHOD.md:161–166` — prospective power bound**

\[
\max\{0,1-2k\Phi(q(\alpha,k)-(m-2\delta)/\sigma)\}.
\]

\[
m>2\delta+[q(\alpha,k)+q(0.1,k)]\sigma.
\]

**`METHOD.md:188–203` — overlap intervals and envelope**

\[
L_i=R_i^2[qF(b_i^-)-b_i^+],\qquad
U_i=R_i^2[qF(b_i^+)-b_i^-]
\]

\[
Y(x)=\max_{\lambda_i\ge0,\ \sum\lambda_i=1,\ \sum\lambda_i X_i\le x}
\sum_i\lambda_i L_i .
\]

The final formula is the most reusable mathematical contribution in this PR.

## 3.3 Mathematical forensic review

| File and lines | Assessment |
|---|---|
| `METHOD.md:5–34` | Correct signed component convention and log differentiation. Pointwise application of the fitted curves is an additional scientific hypothesis. This is explicitly acknowledged. |
| `METHOD.md:36–62` | Necessary and sufficient finite-shell condition is valid. The constructive density is piecewise constant on the shells and zero beyond the final radius. No dynamical equilibrium theorem follows. |
| `METHOD.md:64–82` | Pair bounds and adjacent-shell chord inequality have the correct signs. The NFW integral representation and interior ratio argument are valid. Endpoint limiting cases require the stated closure distinction. |
| `METHOD.md:86–112` | Common scale treatment is correct under the fixed-geometry assumptions. Separate nuisance corners under competing fits are necessary for a conservative separation. |
| `METHOD.md:125–145` | Exact speed-box minimization follows coordinatewise. Negative ceilings require the piecewise-quadratic scale treatment supplied here. |
| `METHOD.md:147–166` | The distance-to-set Lipschitz argument and union bound permit arbitrary correlations under the stated Gaussian marginal assumptions. Correct conditional interpretation. |
| `METHOD.md:176–216` | The prefix and chord envelope is a valid constructive sufficiency proof. The finite-dimensional LP has extremizers supported on at most two abscissae. |
| `METHOD.md:217–253` | Exact feasibility theorem and numerically reported contact thresholds are correctly distinguishable. Parameter witnesses require numerical validation and domain membership. |
| `METHOD.md:255–282` | Softened radial kernel and common-normalization minimax error are consistent. The gas-map discrepancy is a reconstruction diagnostic. |

### Independent reconstruction of the search

I recomputed the morphology sweep using the underlying table fields independently of the submitted search implementation.

| Quantity | Design | Stress |
|---|---:|---:|
| Eligible galaxies | 102 | 102 |
| First pair contrast tests | 31,823 | 31,823 |
| Second pair contrast tests | 31,823 | 31,823 |
| Triple contrast tests | 481,743 | 481,743 |
| NFW pair tests | 31,823 | 31,823 |
| Positive first pair contrasts | 0 | 0 |
| Positive second pair contrasts | 0 | 0 |
| Positive triple contrasts | 18 | 0 |
| Positive NFW contrasts | 322 | 0 |

Every positive candidate had a nonnegative ceiling and an unclipped analytic quadratic root. The positive winner tuples and reported per-galaxy margins matched.

The closest absolute contrast gap for the design sweep was approximately \(0.184625\). For the stress sweep it was approximately \(27.18109\). Ordinary floating-point roundoff is therefore unlikely to change the published search classifications.

### Independent winner calculations

The decisive source rows are:

- `data/MassModels_Lelli2016c.mrt:672,681,686`
- `data/MassModels_Lelli2016c.mrt:1944,1950`
- `data/SPARC_Lelli2016c.mrt:139,198`

Higher-precision corner reconstruction gives:

| Target | Halo ceiling \(U\) | Minimum branch distance \(m\), km/s |
|---|---:|---:|
| NGC1003 | 33.97276367423846 | 0.519001054535095 |
| UGC00731 | 133.08756602192085 | 3.253980941304049 |

These agree with `design.json:9698–9749,9838–9883`.

The original repository interpolation source at `wave3_empirical_audit.py:66–73` has the submitted SHA-256 `b60038ff0cec5f2ff108c98b8db04420dbc564abde4350482c225fc4a4d343ba`. Independent evaluation of both formula expressions over the 130 specified points gave maximum absolute log discrepancy approximately \(3.55\times10^{-15}\).

## 3.4 Blocking findings

### Finding GR-1 — Published rounding can invalidate the decision guarantee

**Severity:** high for the stated prospective decision rule.  
**Locations:** `README.md:36–43,112–113,127–141`, `scores.json:140,150,183–187`, `diagnostics.json:8–9,120–124,201–206`.

UGC00731 is advertised with guaranteed separation \(3.2540\), sufficient noise below \(0.6932\) km/s and tolerable bias below \(1.6270\) km/s.

The actual computed values are:

| Quantity | Published threshold | Computed value |
|---|---:|---:|
| \(m\) | 3.2540 | 3.253980941304049 |
| Zero-bias \(\sigma_{90}\) | 0.6932 | 0.69317219 |
| Zero-noise bias ceiling | 1.6270 | 1.62699047 |
| Wider-map \(\sigma_{90}\) | 0.022 | 0.02184396 |

For example, \(\sigma=0.69319\) satisfies the printed recommendation while

\[
(2.73436879+1.95996398)\,0.69319
=3.2540645328363>m.
\]

The published sufficient-condition theorem cannot certify that setting.

#### Concrete false-rejection witness

Use the genuine adverse \(d=1\) Wave corner

\[
V_W=(32.77873220837122,\ 73.85891289722250).
\]

Let the measurement have zero random noise and hard bias bound

\[
\delta=1.626995<1.6270.
\]

Consider the observed vector

\[
V=(34.40572720,\ 72.23191790).
\]

Its two absolute errors are

\[
1.62699499162878,\qquad1.62699499722250,
\]

both strictly within the assumed bias budget.

Independent high-precision evaluation gives

\[
M(V)=1.6269859474652094\ldots
\]

Using the printed margin gives the rejection cutoff

\[
3.2540-\delta=1.627005.
\]

Hence the printed rule rejects the true Wave hypothesis.

Using the reconstructed margin gives

\[
3.253980941304049-\delta
=1.626985941304049,
\]

which correctly retains it.

**This is a concrete decision-rule counterexample.** It does not invalidate the shell theorem, historical sweep or wide-box overlap conclusions. The full-precision recomputation in `decide.py` avoids this particular printed-table failure.

**Required correction**

Use conservatively directed bounds for operational tables or label all rounded values as descriptive estimates and require recomputation for every decision.

Conservative display values could include \(m\ge3.2539\), \(\sigma<0.6931\), \(\delta<1.6269\) and the wider-map \(\sigma<0.0218\), subject to a corresponding numerical enclosure.

The NGC1003 decision table also requires correction. Its displayed rejection thresholds \(0.2792\) and \(0.2398\) move in the unsafe directions relative to `diagnostics.json:8–9`.

### Finding GR-2 — One-sided distance approximation is insufficient for both strict decisions

**Severity:** medium numerical soundness issue.  
**Locations:** `shell.py:94–134`, `decide.py:14–26`, `shell.py:206–217`.

The bisection returns `low`, a lower endpoint for the distance. The decision calculator uses that approximation for both

\[
M>e,\qquad M<m-e.
\]

A lower endpoint can support the first comparison with an appropriately bounded threshold. The second requires an upper endpoint.

A proof-grade implementation should retain outward enclosures and test

\[
M_{\rm lo}>e_{\rm hi},
\qquad
M_{\rm hi}<m_{\rm lo}-e_{\rm hi}.
\]

If neither strict comparison is certified, retain the applicable hypothesis or report the decision as numerically unresolved.

The current eight-decimal output serialization also means `README.md:43` should describe the saved coefficients as rounded. Operational calculations should recompute them from the selected radii.

### Finding GR-3 — Witness verifier does not independently establish all admissibility conditions

**Severity:** medium oracle coverage issue.  
**Locations:** `verify.py:86–105,135–146`, `overlap.py:93–123`.

The independent witness check reconstructs the two speed predictions, tests the broad shell ordering and checks the stored overlap classification.

Missing independent acceptance conditions include:

- Exactly four expected target/branch identities.
- Exact matching array dimensions before iteration.
- Membership of \(b_W,b_H,s_W,s_H\) in the prescribed stress boxes.
- Positive, finite NFW parameters and consistency of reported auxiliary arrays.
- Strict comparison of reconstructed and reported velocities.

A useful negative control multiplies both `sW` and `sH` by ten. The equality of predicted speeds survives that transformation, while the geometry becomes inadmissible.

The separate regenerated-JSON comparison catches a standalone altered fixture. A common defect in the producer and its own replay remains possible.

Add independent membership checks and a targeted refusal mutation.

## 3.5 Remaining engineering review

| File and lines | Assessment |
|---|---|
| `shell.py:23–50` | Checks pinned sources, dimensions, radius uniqueness and distance consistency. Uses an explicit design-field whitelist. |
| `shell.py:53–87` | Stable `expm1` interpolation and signed radial components. Correct constructive contrast coefficients. |
| `shell.py:137–203` | Search and ranking follow the protocol. The small spacing tolerance is a numerical convention. Independent replay matched the actual candidate sets. |
| `score.py:7–16,33–49` | Hash-pinned protocol and design. Archive contrasts recompute coefficients at full machine precision. |
| `overlap.py:19–57` | Correct affine half-line intersection. Float comparisons at exact contact remain numerical. |
| `overlap.py:60–90` | Finite bisection and numerical NFW inversion. No interval certificate or explicit proof that every arbitrary requested ratio lies inside its numerical search bracket. |
| `diagnostics.py:21–57` | Seeded Gaussian stress simulation. Useful calibration illustration with finite samples and a specific dependence structure. |
| `gasmap.py:14–35` | Pinned FITS payload and checked layout. The limited parser is appropriate for this specific indexed input. |
| `gasmap.py:43–82` | Correct midpoint-kernel design and sensitivity grid. Independent alternative integration agrees. |
| `verify.py:23–83` | Additional 45-digit Decimal calculation reconstructs target corners and roots. Final `near` comparison converts to float at \(10^{-7}\), limiting the acceptance guarantee. |
| `verify.py:108–121` | Repository parity is conditional on the source being present. A standalone pass does not establish that comparison. |
| `verify.py:123–159` | Explicit validation and a deliberate corrupted ceiling. Broader targeted mutation coverage remains necessary. |

### Independent FITS and gas-force audit

Compressed blob SHA:

`7b694c647e01566c3ab3d38a8dd47ec15d07b42b`

Compressed SHA-256:

`9f7bce57460ac31a15f0f4ab410f59eefc8f100b31edef85799b6b419290a87d`

Uncompressed SHA-256:

`c14ffdbfe8f99069dc49665469c23b0f2abd3e23d2b9a269defc947ec4b619e5`

The decompressed payload is 4,224,960 bytes, with a \(1024\times1024\) float32 image and 13,149 nonzero finite pixels.

For an independent basis, the softened ring kernel was evaluated through complete elliptic integrals. Define

\[
A=(R+a)^2+h^2,\qquad B=(R-a)^2+h^2,\qquad m=1-B/A.
\]

Then

\[
K(R,a)=
\frac{\mathbf K(m)+(R^2-a^2-h^2)\mathbf E(m)/B}
{\pi R\sqrt A}.
\]

The independent AGM-based evaluation reproduced the 24 saved trial errors at the reported eight-decimal precision.

| Measure | Reconstructed value |
|---|---:|
| Nominal mismatch | 0.35101285847 |
| Finer grid mismatch | 0.35063796009 |
| Minimum across variants | 0.34282090511 |
| Maximum across variants | 0.36811277879 |
| Meeting 5% tolerance | **0/24** |

The central negative feasibility finding is robust to this independent change of integration method.

All four rounded overlap witnesses were independently reconstructed, including stress-box membership within the printed precision. Maximum speed reconstruction discrepancy was approximately \(1.72\times10^{-7}\) km/s.

## 3.6 Protocol chronology and novelty

GitHub commit records agree with the chronology documented in `REPRODUCE.md:89–100`.

| UTC | Commit | Recorded operation |
|---|---|---|
| 23:03:33 | `102a5b9` | Primary protocol |
| 23:05:34 | `1bf074e` | Target selection and source tables |
| 23:06:16 | `24f61d2` | Archive scoring |
| 23:06:50 | `3134877` | Identifiability supplement |
| 23:08:05 | `cd2c6eb` | Coincident-speed witnesses |
| 23:09:49 | `f81aeb6` | Gas-map protocol |
| 23:10:29 | `486459b` | Gas-map results |
| 23:12:30 | `276e5c5` | Verifier and prospective rule |
| 23:16:29 | `14d6d8e` | Main documentation |
| 23:19:16 | `0e4a574` | Replay documentation revision |

This supports the reported development sequence. It cannot establish independent preregistration or blinding.

The prior literature already considers radial morphology as a discriminatory observable, including [Mercado et al., Hooks & Bends](https://arxiv.org/abs/2307.09507). The source ledger identifies the [SPARC tables](https://zenodo.org/records/16284118) and [HALOGAS release](https://zenodo.org/records/2552349).

| Claim | Classification |
|---|---|
| Shell mass monotonicity and concavity transformation | N0 |
| Concave-envelope LP and distance-to-set Lipschitz property | N0 |
| Combined calibration, overlap, target-selection and prospective power protocol | N1 |
| Negative gas-map feasibility result | N1 computational finding within model |
| Observational discovery or universal gravity exclusion | Explicitly unsupported |

### R4/R5 disposition

- **R4 partial:** zero bare assertions. Optimized replay is reported. The main scripts use sibling imports and lack a demonstrated three-mode isolated harness.
- **R5 partial:** one explicit independent-ceiling corruption, three analytic distance examples and synthetic decision checks. No full refusal-site mutation coverage.
- **Lean/C11:** absent.
- **Scientific scope:** the PR is appropriately cautious about retrospective data, pointwise extrapolation, warp dependence and unknown systematics.

**Verdict — `NEEDS_FIX`.** Retain the mathematical and empirical work. Correct the unsafe operational thresholds and strengthen boundary handling before merging the advertised decision procedure.

---

# 4. Foundation-0/rigid-realizations#23

## 4.1 Identity and inventory

**Exact title:** `Propose a 64-choice tetrahedral chain and independently recheck G160`

**Head:** `6306788b5930a346b1f88d559cccefb71f180150`

[PR](https://github.com/Foundation-0/rigid-realizations/pull/23) · [Pinned dossier](https://github.com/Foundation-0/rigid-realizations/tree/6306788b5930a346b1f88d559cccefb71f180150/notes/tetrahedral-chain) · [Pinned proof](https://github.com/Foundation-0/rigid-realizations/blob/6306788b5930a346b1f88d559cccefb71f180150/notes/tetrahedral-chain/PROOF.md)

All references below are relative to `notes/tetrahedral-chain/`, except the root README.

| Files | Added lines |
|---|---:|
| Root `README.md` | +7 / −2 |
| `.gitignore`, `408.json`, `64.json` | 1, 1, 1 |
| `PROOF.md`, `README.md`, `RUN.txt`, `baseline.md` | 145, 97, 45, 102 |
| `audit.py`, `check.py`, `check_baseline.py`, `check_chain.py` | 170, 174, 276, 95 |
| `compare.py`, `family.py`, `generate.py` | 49, 81, 224 |
| `certs/g160.json`, `certs/minus.json`, `certs/plus.json` | 1, 1, 1 |
| `certs/minus.txt`, `certs/plus.txt` | 64, 64 |

The large single-line JSON certificates were treated as structured integer data.

## 4.2 Exact mathematical statements

**`PROOF.md:11–17`**

```text
R(n) ≥ 4 · 64^k · 144^j · 2^r.
```

```text
R(n) = Ω((2√2)^n),      liminf R(n)^(1/n) ≥ 2√2.
```

Here \(n=5+4k+5j+r\), vertices are labelled, and the direct-motion convention counts reflections separately.

**`PROOF.md:23–28` — support**

```text
O = 0,     U = 2Z,     V = 200Y,
P = ±(4,0,3),         Q = (−63,100,84).
```

The prescribed support graph contains every pair except \(UP\).

**`PROOF.md:32–41` — new squared lengths**

| Bars | Squared target |
|---|---:|
| AH, BH | \(s^2\) |
| AU | \(4+s^2\) |
| BV | \(40000+s^2\) |
| CP | \(26\) |
| DQ | \(21026\) |
| AB | \(2s^2\) |
| AC, AD, BC, BD | \(1+s^2/2\) |
| CD | \(2\) |

**`PROOF.md:49–54` — normalized twelve-equation system**

```text
|a−h|²−1,         a·U − s(|a|²−1)/2,
|b−h|²−1,         b·V − s(|b|²−1)/2,
|e|²−2,           |c|²−1,       |d|²−1,
c·e,              d·e,          c·d,
c·P − s u·(c−P) − s²|u|²/2,
d·Q − s u·(d−Q) − s²|u|²/2.
```

**`PROOF.md:91–95` — multihomogeneous bound**

\[
[\prod z_i^4]\ \prod(2z_i)\prod z_i^{p_i}
\prod_{ij\ {\rm internal}}(z_i+z_j).
\]

**`PROOF.md:131–135` — uniform contraction**

\[
\|M\|_\infty
\left[
\frac{\|F_0(y)\|_\infty+1000T}{r_0}
+24r_0+1000T
\right]<\frac1{100}.
\]

**`README.md:40–44` — integer-certificate acceptance inequality**

\[
\frac{|(AF(c))_i|}{\rho}
+\operatorname{rowSumAbs}(I-AJ(c))_i
+6\rho\sum_e|A_{ie}|t_e^2<1.
\]

## 4.3 Mathematical forensic review

| File and lines | Assessment |
|---|---|
| `PROOF.md:7–19` | Correct direct-motion counting convention. Reflection halves the total count once when passing to full Euclidean congruence. Generic complex saturation is restricted to \(j=0\). |
| `PROOF.md:23–43` | The support is a five-vertex, nine-edge \(K_5-e\). Two independent three-sphere intersections give four regular direct placements. Coupling via the preceding \(A\) is genuine. |
| `PROOF.md:47–56` | The normalized row operations follow from subtracting and averaging squared-distance residuals. Invertibility requires \(s>0\). The limiting system is an extended algebraic system. |
| `PROOF.md:58–73` | The four-circle decomposition and orthogonal-frame split give \(4\cdot2\cdot2\cdot4=64\). The strict inequalities on \(P,Q,P\times Q\) exclude crossings and branch overlap. |
| `PROOF.md:73` | Differential argument correctly removes all infinitesimal directions in each limiting branch. Independent integer/rational inverse checks reinforce this step. |
| `PROOF.md:77–87` | Correct simultaneous implicit-function argument for every fixed finite chain. The recurrence \(h=T a_{\rm prev}\) prevents uncontrolled accumulated translation after rescaling. |
| `PROOF.md:83–87` | Generic rigidity preservation follows from the nonzero new-block determinant and product of polynomial minors. Real simultaneous extension requires the extra geometric assumptions. |
| `PROOF.md:91–101` | Orientation count, generic complex cap and matching lower bound are internally consistent. The argument excludes additional affine roots at the certified inputs by a special perturbation preserving an assumed extra root. |
| `PROOF.md:105–121` | Rounding-error propagation and support-coordinate estimates are sound for the scheduled scales. |
| `PROOF.md:125–135` | The contraction derivation is sound subject to the scale qualification in RR-1 below. |
| `PROOF.md:139–145` | The G160 triangle similarity factor \(5/3\) is correct. The argument distinguishes the earlier 132 lengths from the compatible 144 witness. |
| `baseline.md:59–85` | The finite 66-shape nonedge separation and generic global-rigidity argument are separate results. The rational stress/minor and generic measurement-map argument are valid within their respective hypotheses. |
| `baseline.md:87–102` | Correct K4-free orientation bound and distinction between pinned additions and host-edge replacements. |

### Finding RR-1 — Uniform rounded-scale statement requires the scheduled lower scale

**Severity:** medium proof-scope correction.  
**Locations:** `PROOF.md:105,121,125–135`, `family.py:23,45–54`.

The proof defines

\[
T=10^{-18},\qquad z=T^k,\qquad g=10^{-42}z^2.
\]

The actual family uses

\[
s_i=T^{k+1-i},
\]

so \(s_i\ge T^k\), and consequently

\[
g/s_i^2\le10^{-42}.
\]

Section 7 describes the rounded system using the broader condition \(0<s\le T\). That condition alone is insufficient for the stated rounding estimate.

For example, take \(k=1\). Then \(g=10^{-78}\). If \(s=10^{-100}\), the prescribed length \(\sqrt2s\) rounds down to zero on the fixed grid. The normalized fifth row suffers a change of magnitude 2, violating

\[
\|F-F_0\|_\infty\le1000T=10^{-15}.
\]

The actual generator never creates such a scale.

**Recommended correction**

Quantify the rounded uniform estimate over the scheduled \(s_i\), retaining the exact-multiple conditions for AH and BH. Alternatively state the complete grid compatibility and \(g/s^2\) hypotheses explicitly.

This is a repair of the written quantifier. The generated family and its verified count survive.

### Finding RR-2 — Scale comment differs from the physical-coordinate convention

**Severity:** low documentation issue.  
**Location:** `generate.py:119–121` versus `PROOF.md:137`.

The generator comment describes multiplication by two. The physical moderate-scale system uses the factor 2000, yielding \(2a,2b\) and \(a+b+2000ic,a+b+2000jd\).

The implemented formulas are consistent with the proof's physical scaling. Correct the comment.

## 4.4 Independent certificate arithmetic

A separate BigInt implementation evaluated every submitted dyadic certificate box and its pairwise separation.

| Certificate | Boxes | Maximum normalized contraction bound |
|---|---:|---:|
| `certs/plus.json` | 64 | \(2.70147\times10^{-7}\) |
| `certs/minus.json` | 64 | \(2.70292\times10^{-7}\) |
| `certs/g160.json` | 144 | \(9.22749\times10^{-11}\) |
| `64.json` | 64 | \(1.89647\times10^{-7}\) |
| `408.json` | 408 | \(3.38378\times10^{-9}\) |
| **Total** | **744** | All strictly below 1 |

The independent exact evaluation matched the fractions and separations in `RUN.txt:22–27,33–36`.

For the two limiting systems, independent centered differences of the quadratic equations and fraction-free elimination gave:

| Quantity | Independent result |
|---|---:|
| Uniform boxes | 128 |
| Minimum center separation | \(22104164487903377199/10^{20}\) |
| Maximum residual | \(8.5\times10^{-19}\) |
| Maximum inverse norm | \(<59.356\) |
| Worst uniform contraction bound | \(<0.000060781\) |
| Required bound | \(<0.01\) |

There is significant slack in the uniform certificate.

The existing 132 certificate was also retrieved at the reviewed SHA. Independent interval calculations reproduced:

\[
q_{\max}\le498770/10^9,
\]

\[
\min\text{ nonedge squared-distance gap}
\ge1071943/10^{12},
\]

\[
\min|\det(\text{quadruple differences})|
\ge392354182/10^{12}.
\]

All 66 original representatives and their reflections are separated. The ten stress completions independently gave

\[
\det R=-55440,
\]

with ten nonzero order-four stress minors and equilibrium.

Independent orientation enumeration reproduced

\[
(2,4,16,64)
\]

and the K4-free caps

\[
(2,4,16,48).
\]

## 4.5 Code and oracle review

| File and lines | Assessment |
|---|---|
| `check.py:25–37,56–85` | Explicit keyed-object and integer-array checks. Rejects repeated keys, noninteger required coordinates, malformed dimensions, repeated edges, loops and invalid endpoints. |
| `check.py:86–118` | Correct common dyadic scale, separation test, Jacobian variation and strict contraction inequality. |
| `check.py:121–147` | Five deliberately corrupted inputs with targeted refusal reasons. |
| `check_chain.py:19–32` | Exact rational inverse elimination. |
| `check_chain.py:43–76` | Correct limiting Jacobian and norm checks. The program consumes the analytic \(1000T\) envelope as a separately justified bound. |
| `check_baseline.py:33–86` | Strict input parser, published edge-length verification and rational pin-height enclosure. |
| `check_baseline.py:93–175` | Correct handling of irrational pinned-height uncertainty, row variation, nonedge interval gaps and signed-volume enclosures. |
| `check_baseline.py:197–240` | Exact generic stress calculation and exhaustive K4-free orientation enumeration. |
| `family.py:20–72` | Integer square root, exact rational lengths, independently checkable grid brackets, edge-count check and correct G160 remapping. |
| `generate.py:60–95,143–205` | Decimal numerical discovery and candidate generation. Search can miss roots. Independent exact acceptance prevents those approximations from establishing unverified counts. |
| `audit.py:25–36,63–130` | Specific-error subprocess checks, independent bar reconstruction, five graph sizes, support and seed verification. |
| `audit.py:133–165` | Auxiliary support-volume checks, negative controls and claimed byte-regeneration procedure. |
| `compare.py:14–42` | Hash-allowlisted upstream G1664 translation with explicit anchor conditions. Optional external dependency. |

### R4/R5 disposition

- **R4 partial:** clean AST, zero floating literals in the seven Python files, explicit checks and isolated subprocesses. Decimal discovery remains finite-precision arithmetic. `audit.py:26` fixes child invocation to `-I -B`, so optimizing the parent alone does not establish optimized-child parity.
- **R5 partial:** particularly good diagnostic-specific negative coverage, including the five baseline corruptions, excessive-scale rejection, altered squared length and checker self-tests. Exhaustive guard mutation remains unestablished.
- **Lean/C11:** none added. The cited Besevic work has separate upstream formal verification. This PR introduces its own written arguments and Python certificates.
- **Unreplayed upstream claims:** generation byte identity, the two existing test suites totaling 24 reported tests, and optional external G1664 certificate comparisons were not run during this audit.

## 4.6 Law-4 assessment

The historical baselines agree with the relevant primary records.

- [Bartzos et al.](https://arxiv.org/pdf/1811.12800) report the original 132 G160 realizations.
- [Bartzos, Emiris and Schicho](https://arxiv.org/pdf/2005.14485) develop the multihomogeneous orientation bounds.
- [Besevic's December 2 work](https://hexagonmath.org/2612.00246v2) reports 144 G160 and 780 G1664 realizations.
- [Besevic's December 8 work](https://hexagonmath.org/2612.00798v1) reports 792 G1664 realizations, giving 396 per oriented tetrahedral support.

The submitted growth comparison is arithmetically correct:

\[
64^3=262144>156816=396^2,
\]

hence

\[
64^{1/4}=2\sqrt2>396^{1/6}.
\]

| Claim | Classification |
|---|---|
| 132 and 144 G160 witnesses | N0 replication |
| Sphere lifting, orientation counting and common perturbation | N0 |
| Complex four-vertex multiplier benchmark | N0 |
| Simultaneous real 64-branch saturation with coupled scales | N1, substantial candidate result |
| Explicit rational family and uniform contraction construction | N1 |
| General maximal growth rate over all rigid graphs | Unestablished |
| G160 reaching 160 real classes | Open |

The supplementary 408 certificate changes the attachment graph. It supplies no improvement to G1664 itself.

**Verdict — `MINOR_POLISH`.** Strongest candidate mathematical advance among the three. Repair the rounded-scale quantifier and retain the claim-for-review status pending independent specialist assessment.

---

# 5. Cross-PR hygiene and verification summary

| Gate | #117 | #33 | #23 |
|---|---:|---:|---:|
| Changed source lines inspected | 2,792 | 16,643 | 1,599 |
| Python AST lines | 945 | 819 | 1,069 |
| Bare `assert` | 0 | 0 | 0 |
| Python float literals | 28 | 133 | 0 |
| Added Lean files | 0 | 0 | 0 |
| Added C/C11 files | 0 | 0 | 0 |
| Detected `/home/<user>` paths | 0 | 0 | 0 |
| Detected `Track S*`, `SOP-*`, `LPI-*` identifiers | 0 | 0 | 0 |
| Detected credential patterns | 0 | 0 | 0 |
| New manifest entries independently matched | 20/20 | 22/22 | No new manifest |

The hygiene scan covered added text and gravity's compressed and decompressed image bytes. Public repository references, commit identifiers, public issue numbers and author credits were distinguished from private operational identifiers.

Zero detected secret patterns is a scan result. It cannot establish the absence of every possible encoded secret.

The word `admit` in gravity's mathematical prose and `unsafe-inline` in the local HTML content-security policy are unrelated to Lean proof holes.

---

# 6. Law-5 Stage A — Bare mathematical operators

## 6.1 Local receipt reconciliation

I read the first 35 lines of all five requested `FINDINGS_ASTRA_*_DEC11.md` receipts, checked the local commit identities and inspected the relevant Lean definitions and exact Python oracles.

| Local work | Pinned commit | Recorded assurance |
|---|---|---|
| [math0#87](https://github.com/Foundation-0/math0/pull/87) | `d471df6c11af32f838f9a86783abd6075b315053` | 55/55 `[]` |
| [continuum#46](https://github.com/Foundation-0/continuum/pull/46) | `efb30617093b0facfc80b03941837d366901a429` | 157/157 `[]` |
| CAD certificates | `c4d6550b38b4b7bf3c93c73156887fbdd4af6164` | 409 theorem declarations, `[]` |
| Verge-Phys | `8d015c8e4a071aabd3c4ffd2db4d57fc18f04459` | 36/36 `[]` |
| Sharaf cubics | `847ac6f292d167b40bfe8247defbaaedda2e80b8` | 91 public theorem declarations, `[]` |

**Status correction:** the requested math0#87 and continuum#46 were both open at the GitHub snapshot. Their heads matched the local receipts. The receipts themselves recorded local development before publication. I use their pinned mathematical content without attributing a merged status.

These Lean results are receipt evidence. This pass did not rebuild or rerun their proof checkers.

## 6.2 Operator normalization

Remove the scientific and engineering vocabulary.

| Source | Typed input | Bare operator | Output or obstruction |
|---|---|---|---|
| #117 | Weighted linear observations of a symmetric form and free translations | \(\inf_u\|D^{1/2}(Ru+Fe)\|^2\) | Schur complement, rank and residual |
| #33 | Increasing abscissae with interval-valued ordinates | Prefix/chord maximum and signed divided differences | Concave monotone extension or separating inequality |
| #23 | Squared pairwise distances with fixed anchors | \(x\mapsto(\|x_i-x_j\|^2)_{ij}\), Jacobian and interval contraction | Regular roots and branch ambiguity |
| math0 | Nonnegative weighted graph and fixed boundary values | \(\min_p\sum w_{ij}(p_i-p_j)^2\) | Harmonic extension and response classification |
| continuum | Signed quadratic distance matrix and balanced weights | \(w\mapsto(-w^TDw,(Dw)_i-(Dw)_j)\) | Quadratic moment and polarized readings |
| CAD | Three planar directions and squared observations | \(v\mapsto(v_x^2,v_y^2,v_xv_y)\) | Metric recovery, determinant and ambiguity |
| Verge-Phys | Ordered vector pair | \((u,v)\mapsto(u\cdot u,u\cdot v,v\cdot v)\) | Orthogonal invariants and exact endpoint relations |
| Sharaf/Bregman | Positive scalars | \(G(x,m)=(x-m)^2(x+2m)\) | Cubic tangent defect |

Three exact structural intersections emerge.

1. Squared distances polarize into Gram observations.
2. Eliminating a free scalar produces weighted variance.
3. A balanced three-point functional extracts a unique quadratic coefficient and a signed concavity defect.

The next sections test these using unchanged receiving operators and real or explicit rational inputs.

---

# 7. Law-5 Stage B — Braid 1: missing-edge completion

**Verdict: `TRANSFER_PASS`**

**Participating sources:** #117, #23, continuum#46, CAD and Verge-Phys.

## Step 1 — Bare form

Take five labelled points \(A,B,C,U,V\in\mathbb R^3\). Suppose all squared distances except \(D_{UV}\) are given.

The specified graph is \(K_5-e\).

This graph occurs exactly in both peer PRs.

| Abstract label | #117 | #23 |
|---|---|---|
| \(A\) | \(b_0\) | \(O\) |
| \(B\) | \(b_1\) | \(V_{\rm support}\) |
| \(C\) | Interior pin \(P\) | \(Q\) |
| \(U\) | \(b_2\) | \(U_{\rm support}\) |
| \(V\) | \(b_3\) | \(P_{\rm support}\) |
| Missing pair | \(b_2b_3\) | \(UP\) |

The nine measured bars are identical as a labelled constraint pattern.

## Step 2 — Exact structural match

Translate \(A\) to zero. Let \(u=B-A,\ v=C-A\), and define

\[
G=
\begin{pmatrix}
D_{AB}&(D_{AB}+D_{AC}-D_{BC})/2\\
(D_{AB}+D_{AC}-D_{BC})/2&D_{AC}
\end{pmatrix}.
\]

For \(Z\in\{U,V\}\), define

\[
p_Z=\frac12
\begin{pmatrix}
D_{AZ}+D_{AB}-D_{BZ}\\
D_{AZ}+D_{AC}-D_{CZ}
\end{pmatrix}.
\]

Assuming \(G\succ0\), set

\[
h_Z^2=D_{AZ}-p_Z^TG^{-1}p_Z,
\]

\[
\mu=D_{AU}+D_{AV}-2p_U^TG^{-1}p_V.
\]

Orthogonal decomposition yields the exact missing-edge polynomial

\[
\boxed{
(D_{UV}-\mu)^2=4h_U^2h_V^2.
}
\]

When both heights are positive there are two possible missing squared distances

\[
D_\pm=\mu\pm2\sqrt{h_U^2h_V^2}.
\]

For a fixed ordered nondegenerate triangle there are four labelled direct-motion solutions, given by the two independent height signs.

The missing squared distance distinguishes the two relative-sign branches. A simultaneous reflection exchanges the two representatives within each branch.

### Connection to continuum#46

Use the unchanged signed metric with the spatial embedding

\[
X_i=(0,x_i).
\]

The continuum interval table becomes

\[
D^\eta_{ij}=-\|x_i-x_j\|^2.
\]

For the balanced probe \(w=e_k-e_0\), the theorem at `CausalGram/Moments.lean:110–123` gives

\[
\Delta_{0j}=-2(x_k-x_0)\cdot(x_j-x_0).
\]

Therefore \(-\Delta_{0j}/2\) directly reconstructs each required Gram entry.

The corresponding \(\tau\) is negative for nonzero spatial probes. The polarization theorem applies. The oriented causal inversion theorem at `Moments.lean:126` requires positive \(\tau\), which is absent.

### Connection to CAD

Use the planar direction triple

\[
e_1,\quad e_2,\quad e_1-e_2.
\]

Its determinant is

\[
\Delta=(e_1\times e_2)
(e_2\times(e_1-e_2))
((e_1-e_2)\times e_1)=-1.
\]

The squared edge measurements determine the same three independent entries of \(G\).

Relevant source:

- `astra-w2b-cad-cert/Cad/Metric.lean:27,52–57`
- `astra-w2b-cad-cert/Cad/Ambiguity.lean:166–175`
- `astra-w2b-cad-cert/cad.py:85–119,141–156`

### Connection to Verge-Phys

`astra-m3-physcompiler/phys/infer.py:55–57` computes

\[
(u\cdot u,\ u\cdot v,\ v\cdot v).
\]

This is the same three-entry face Gram observation.

The orientation of the full three-dimensional configuration requires the remaining height-sign information.

## Step 3 — Unchanged transfer checks

I exercised the inspected local functions `matrix`, `reduce_intervals`, `_gram`, `delta`, `length2` and, for rational-length inputs, `_metric`.

### Instance A — #23 support

Take

\[
A=O,\quad B=(0,200,0),\quad C=(-63,100,84),
\]

\[
U=(0,0,2),\quad V=(4,0,3).
\]

The CAD oracle receives lengths \(200,145,145\) in its ordinary rational-length interface.

It returns exactly

\[
G=\begin{pmatrix}
40000&20000\\
20000&21025
\end{pmatrix}.
\]

The unchanged continuum reduction and Verge pair-Gram calculation return identical entries.

\[
\det G=441000000,\qquad
h_U^2=\frac{36}{25},\qquad h_V^2=25,\qquad \mu=29.
\]

Consequently,

\[
\boxed{(D_{UP}-29)^2=144}
\]

and

\[
\boxed{D_{UP}\in\{17,41\}.}
\]

The two support signs in #23 are exactly the missing-distance ambiguity predicted by the transferred calculation.

### Instance B — #117 FCC split

Take

\[
A=(0,0,0),\quad B=(0,1,1),\quad
C=(2/3,1/2,1/2),
\]

\[
U=(1,0,1),\quad V=(1,1,0).
\]

The exact squared-measurement calculation gives

\[
G=\begin{pmatrix}
2&1\\1&17/18
\end{pmatrix},
\qquad \det G=\frac89,
\]

\[
h_U^2=h_V^2=\frac12,\qquad\mu=1.
\]

Hence

\[
\boxed{(D_{23}-1)^2=1}
\]

and

\[
\boxed{D_{23}\in\{0,2\}.}
\]

The zero branch places the two unresolved terminals at the same point. The prescribed independent periods and nondegenerate FCC simplex exclude that branch. The positive barycentric placement also requires the terminals to lie on opposite sides of the pinned face.

The value 2 is selected by the actual lattice specification.

Here the squared data are rational while some lengths are irrational. The checked transfer uses CAD's exact determinant and quadratic-form evaluation. Its rational-length calibration interface is not being claimed to accept irrational lengths.

### Negative control

Deleting the third CAD observation on the #23 face returns `F_METRIC_UNDERDETERMINED`, with distinct SPD candidates

\[
(40000,0,21025),\qquad(40000,14500,21025).
\]

The calibration cannot identify a unique face metric from those two observations.

## Step 4 — Pass/fail

| Proposed transfer | Result |
|---|---|
| Signed interval polarization → Euclidean Gram entries | `TRANSFER_PASS` |
| CAD three-direction measurement map → pinned triangular Gram | `TRANSFER_PASS` |
| Verge pair Gram → same face Gram | `TRANSFER_PASS` |
| Nine distances → exact missing-distance polynomial | `TRANSFER_PASS` |
| Nine distances alone → unique global realization | `NO_TRANSFER` |
| Spatial-only balanced probes → causal-order recovery | `NO_TRANSFER` |
| #117 infinitesimal rigidity → unique unconstrained finite realization | `NO_TRANSFER` |

**The key discovery is that the same nine-distance graph supports both the lattice's local rigidity and the chain's finite branch multiplicity.** The precise relationship is visible after separating the Gram data, orientation signs and periodic constraints.

---

# 8. Stronger consequence — exact determinant transfer for the edge split

This is the highest-value unified theorem identified in the audit.

## 8.1 Pinned completion determinant

For the two free apexes over the pinned face, let \(J\) be the \(6\times6\) Jacobian of the six squared-distance equations with respect to their six coordinates.

The Jacobian is block diagonal. Each three-sphere block has determinant of absolute value

\[
8\sqrt{\det G}\,|h_Z|.
\]

Therefore

\[
\boxed{
(\det J)^2=2^{12}(\det G)^2 h_U^2h_V^2.
}
\]

Equivalently,

\[
\boxed{
(\det J)^2=2^8(\det G)^2(D_+-D_-)^2.
}
\]

This directly connects branch separation to regularity.

| Instance | \(\det G\) | Missing squared distances | \(|\det J|\) |
|---|---:|---:|---:|
| #117 | \(8/9\) | \(0,2\) | \(256/9\) |
| #23 | \(441000000\) | \(17,41\) | \(169344000000\) |

Both equalities were independently checked using exact rational determinant evaluation.

## 8.2 General edge-split Jacobian multiplier

Now start with a complete nondegenerate terminal tetrahedron \(b_0,b_1,b_2,b_3\), remove edge 23 and insert a free pin

\[
P=\sum_{i=0}^{3}\lambda_i b_i,\qquad\sum_i\lambda_i=1.
\]

Let

\[
B=[b_1-b_0\ \ b_2-b_0\ \ b_3-b_0].
\]

Use a compatible pinned-coordinate chart for an initially square rigidity system. Let \(J_{\rm old}\) and \(J_{\rm split}\) denote the corresponding squared-distance Jacobians before and after replacement, with the other five tetrahedral rows retained.

The proposed exact identity is

\[
\boxed{
(\det J_{\rm split})^2
=
64(\lambda_2\lambda_3)^2
(\det B)^2
(\det J_{\rm old})^2.
}
\]

### Derivation

For the half-Jacobian rows \(R_{ij}\), barycentric equilibrium gives

\[
\sum_i\lambda_iR_{Pi}
=
\sum_{i<j}\lambda_i\lambda_jR_{ij}.
\]

The new-pin columns cancel in this combination.

Subtract the five retained terminal rows. The remaining old-coordinate row is

\[
\lambda_2\lambda_3R_{23}.
\]

The complementary three arm equations contribute the corresponding barycentric cofactor of the terminal volume. The coefficient introduced in forming the weighted row cancels that cofactor's barycentric factor.

The resulting half-Jacobian determinant multiplier is, up to orientation,

\[
\lambda_2\lambda_3\det B.
\]

The squared-distance system gains three rows, introducing the additional \(2^3\) multiplier. Squaring removes the ordering sign.

This yields both a generic regularity criterion and an explicit degeneration factor.

### Executed checks

| Input | \(\det B\) | \(\lambda_2,\lambda_3\) | \(|\det J_{\rm old}|\) | \(|\det J_{\rm split}|\) |
|---|---:|---|---:|---:|
| #117 actual split | 2 | \(1/3,1/3\) | 16 | \(256/9\) |
| #117 alternate pin | 2 | \(1/6,1/6\) | 16 | \(64/9\) |
| #117 degenerate pin | 2 | \(0,0\) | 16 | 0 |
| #23 positive support | 1600 | \(525/8,-63/4\) | 12800 | 169344000000 |
| #23 reflected support choice | −1600 | \(525/8,63/4\) | 12800 | 169344000000 |

An additional 89 nondegenerate seeded integer-coordinate cases satisfied the exact squared identity.

The #23 labels in this calculation use \(O,V,U,P\) as the old tetrahedron and \(Q\) as the inserted point. Signed barycentric coefficients are admissible for the algebraic determinant identity. The positive-arm mechanics of #117 still require positive weights.

**Assessment:** this is a concrete, independently checked algebraic follow-up awaiting formalization. It should be treated as an N1 synthesis candidate pending the relevant general rigidity-determinant literature comparison.

---

# 9. Law-5 Stage B — Braid 2: Dirichlet variance and shell obstruction

**Verdict: `TRANSFER_PASS`**

**Participating sources:** #117, #33, math0#87, CAD, continuum#46 and the Sharaf cubic operator.

## Step 1 — Bare form

For positive weights \(h_i\) and scalar values \(d_i\), define

\[
\mathcal V(h,d)=\min_c\sum_i h_i(d_i-c)^2.
\]

The minimizer and value are

\[
c_*=\frac{\sum_i h_id_i}{\sum_i h_i},
\]

\[
\mathcal V=\sum_i h_i d_i^2-
\frac{(\sum_i h_i d_i)^2}{\sum_i h_i}.
\]

This is exactly the energy of a scalar star graph with fixed terminal values \(d_i\) and one free center.

## Step 2 — Exact structural match

The #117 split loss in `PROOF.md:95–105` is exactly \(\mathcal V(h,d)\).

The local math0 source `GraphRayleigh/Dirichlet.lean:92` proves

\[
E_G(q)-E_G(p)=E_G(q-p)
\]

for a harmonic \(p\) and boundary-compatible \(q\).

For the one-center star, this becomes

\[
\sum_i h_i(d_i-c)^2
=
\mathcal V(h,d)
+\left(\sum_i h_i\right)(c-c_*)^2.
\]

The scalar elimination is identical.

The exact peer-to-local transfer is therefore stronger than a resemblance between stiffness matrices and graph Laplacians.

## Step 3A — Unchanged math0 classification on the FCC loss

For #117, in edge order \(01,02,03,12,13,23\),

\[
8h=(1,2,2,2,2,4).
\]

Choose a realizable independent seed-strain observation with the first five values zero and the last one nonzero. The five equal-valued boundary nodes coalesce. The resulting star has conductances \(9\) and \(4\).

Take integer boundary values \(0,221\), let \(G\) contain the conductance-9 edge, let \(H\) contain the conductance-4 edge, and use \(m=1,n=2\).

The three harmonic centers are

\[
p=0,\qquad q=68,\qquad r=104.
\]

The unchanged `test_rayleigh.py:105–141` classification oracle returns

\[
\boxed{
(A,B,D,F)=(195364,135252,93636,206856).
}
\]

The local classification variables give

\[
X=176868,\qquad Y=78608.
\]

Direct exact evaluation establishes

\[
AD-B^2=0,\qquad FX-2B^2=0,
\]

\[
2AY-4(A-B)^2-FY=0.
\]

The graph oracle reports zero lower and upper classification residuals, and tangent residual 22032.

This is an unchanged instance of the single-edge extremal response described by `GraphRayleigh/Sharpness.lean:41` and the classification at `GraphRayleigh/Classification.lean:132`.

**Boundary:** the transferred quantity is the scalar variance loss. Doubling the artificial scalar conductance does not itself supply another physical FCC cell satisfying the original budget and geometric constraints.

## Step 3B — Exact shell-defect operator

For three ordered abscissae \(X_1<X_2<X_3\), define

\[
a=X_2-X_1,\qquad b=X_3-X_2,
\]

\[
q=(b,-(a+b),a),
\]

\[
L=q\cdot Y=bY_1-(a+b)Y_2+aY_3.
\]

Then

\[
q\cdot\mathbf1=0,\qquad q\cdot X=0.
\]

Let

\[
s_1=\frac{Y_2-Y_1}{a},\qquad
s_2=\frac{Y_3-Y_2}{b}.
\]

The exact identities are

\[
L=ab(s_2-s_1)
\]

and

\[
\boxed{
\min_c\left[a(s_1-c)^2+b(s_2-c)^2\right]
=\frac{L^2}{ab(a+b)}.
}
\]

This is #117's weighted-variance elimination on two observations, and exactly math0's two-terminal star.

The one-sided violation of nonincreasing shell slopes is

\[
\boxed{
\min_{t_1\ge t_2}
a(s_1-t_1)^2+b(s_2-t_2)^2
=
\frac{[L]_+^2}{ab(a+b)}.
}
\]

When \(s_1<s_2\), the constrained optimum pools both values at their weighted mean. Otherwise the input is already ordered.

This yields a quantitative violation measure missing from the peer PR's signed yes/no shell comparison.

### CAD determinant transfer

Use the unchanged CAD rows on

\[
v_i=(1,X_i).
\]

Their measurement matrix has rows

\[
(1,X_i^2,X_i).
\]

The exact determinant factorization gives

\[
\Delta_{\rm CAD}=-ab(a+b).
\]

If the observations interpolate as

\[
Y_i=A+BX_i+CX_i^2,
\]

then

\[
\boxed{L=-C\Delta_{\rm CAD}.}
\]

The shell condition is \(C\le0\).

The determinant and coefficient extraction transfer unchanged. The SPD acceptance condition has a different purpose and must remain outside the shell criterion.

### Causal Gram transfer

Embed each pair \((X_i,Y_i)\) as

\[
Z_i=(X_i+Y_i,\ X_i-Y_i)
\]

in a two-coordinate signed quadratic space.

The interval matrix is

\[
D_{ij}=4(X_j-X_i)(Y_j-Y_i).
\]

The balanced moment is

\[
P=\sum_iq_iZ_i=(L,-L).
\]

The unchanged `tau_eq` and `delta_eq` identities yield

\[
\boxed{\tau=0,\qquad \Delta_{13}=4(a+b)L.}
\]

This is an exact signed certificate for the same concavity defect.

The probe is null. Any attempted transfer of timelike causal inversion would violate its hypotheses.

## Step 3C — Executed rational examples

Use the actual gravity transformation \(X_i=r_i^3\) with \(r=(1,2,3)\), giving

\[
X=(1,8,27),\qquad a=7,\quad b=19,\quad q=(19,-26,7).
\]

### Positive violation

Let

\[
Y=(16,25,64).
\]

Then

\[
s_1=9/7,\qquad s_2=39/19,\qquad L=102.
\]

The unchanged local oracles gave:

| Operator | Exact result |
|---|---:|
| CAD determinant | \(-3458\) |
| Recovered quadratic coefficient \(C\) | \(51/1729\) |
| Balanced interval \(\tau\) | 0 |
| Balanced interval \(\Delta_{13}\) | 10608 |
| Harmonic center | \(24/13\) |
| Dirichlet energy | \(5202/1729\) |

And exactly

\[
\frac{102^2}{3458}=\frac{5202}{1729}.
\]

### Negative control

Change only the middle ordinate to obtain

\[
Y=(16,36,64).
\]

Now

\[
L=-184,\qquad C=-92/1729,\qquad
\Delta_{13}=-19136.
\]

The physical concavity requirement passes. The CAD metric oracle correctly abstains with `F_METRIC_NON_SPD`.

This is a decisive rejection of the proposed equivalence between positive-definite metric calibration and shell feasibility.

### Actual peer-data transfer

Using `overlap.json:83–145` for NGC1003, \(d=1\), I treated the serialized radii and halo accelerations as exact decimal rationals.

The independent unchanged operator reductions gave

\[
s_1=10.247398190787871\ldots,
\]

\[
s_2=8.927233812118677\ldots,
\]

\[
L=-\frac{287641118427167565346273}
{1953125000000000}<0.
\]

The sign, CAD coefficient identity, balanced interval formula and Dirichlet energy identity all held exactly for the rounded witness.

This is a real data transfer check in addition to the synthetic controls.

## Step 4 — Pass/fail

| Proposed transfer | Result |
|---|---|
| #117 weighted edge-loss → math0 scalar Dirichlet star | `TRANSFER_PASS` |
| FCC single-observation loss → math0 extremal classification | `TRANSFER_PASS` |
| Shell divided difference → two-value Dirichlet variance | `TRANSFER_PASS` |
| CAD quadratic coefficient → signed shell defect | `TRANSFER_PASS` |
| Balanced signed interval → shell defect | `TRANSFER_PASS` |
| CAD SPD acceptance → halo-model acceptance | `NO_TRANSFER` |
| Null moment → oriented causal inversion | `NO_TRANSFER` |
| Four-vertex scalar reduction → full six-component elastic tensor equivalence | `NO_TRANSFER` |

---

# 10. Sharaf cubic gap → quantitative shell inequality

**Verdict: `TRANSFER_PASS` for the unchanged scalar gap.**

This is an additional consequence of Braid 2.

The Bayt receipt and `studies/sharaf-cubics/SharafCubics.lean:42` establish the nonnegative cubic defect

\[
G(x,m)=x^3+2m^3-3m^2x=(x-m)^2(x+2m).
\]

The inspected continuum implementation at `expedition-synthesis/portal78_homotopy_bregman_bridge.py:283–293` computes

\[
D_{\rm cubic}(p,q)=\frac13\sum_iG(p_i,q_i)
\]

on the positive rational domain.

## 10.1 Exact transfer

Take \(m=r_2\) and

\[
a=m^3-r_1^3,\qquad b=r_3^3-m^3,\qquad
q=(b,-a-b,a).
\]

Use the unchanged cubic gap with reversed arguments:

\[
G(m,r)=m^3+2r^3-3mr^2.
\]

Since

\[
q\cdot\mathbf1=q\cdot r^3=0,
\]

summing gives

\[
\boxed{
-3m\,q\cdot r^2
=bG(m,r_1)+aG(m,r_3)>0.
}
\]

Thus a positive constant acceleration \(H\), with \(Y_i=Hr_i^2\), satisfies the shell condition with an explicit, strictly positive margin.

The same applies to

\[
H(r)=Ar+B,\qquad A,B\ge0,
\]

where the \(Ar^3\) mass contribution cancels and the \(Br^2\) contribution gives the exact gap.

## 10.2 Unchanged transfer check

For \(r=(1,2,3)\),

\[
q=(19,-26,7).
\]

The actual continuum cubic function returned

\[
G(2,1)=4,\qquad G(2,3)=8.
\]

Therefore

\[
19\cdot4+7\cdot8=132.
\]

Direct calculation gives

\[
q\cdot r^2=19-104+63=-22,
\]

hence

\[
-3\cdot2\cdot(-22)=132.
\]

Exact equality.

## 10.3 Stronger NFW consequence

Suppose the mass samples admit the supporting-line inequalities

\[
Y_i\le Y_2+s(r_i^2-m^2),\qquad i\in\{1,3\},\quad s>0.
\]

Then

\[
\boxed{
-3m\,q\cdot Y
\ge
s\left[bG(m,r_1)+aG(m,r_3)\right]>0.
}
\]

For the NFW mass expression in `gravity/METHOD.md:40–44`,

\[
Y(r)=A r_s^2
\left[\log(1+r/r_s)-\frac{r}{r_s+r}\right],
\]

one has

\[
\frac{dY}{d(r^2)}
=\frac{A}{2(1+r/r_s)^2}.
\]

This derivative is decreasing. The tangent at \(r=m\) supplies the required support inequality with

\[
s=\frac{A}{2(1+m/r_s)^2}.
\]

The cubic defect therefore supplies a quantitative lower margin for this class, conditional on the analytic supporting-line premise.

**NO_TRANSFER:** decreasing acceleration alone is insufficient. For \(r=(1,2,3)\), take \(H=(4,1,1)\). Then \(Y=(4,4,9)\) and \(q\cdot Y=35>0\).

The Sharaf root-classification and root-isolation theorems do not transfer to the general shell feasibility problem.

---

# 11. Exact-operator rejection ledger

| Suggested connection | Decision | Decisive obstruction |
|---|---|---|
| Tetrahedron gives a universal four-vertex Rayleigh classifier | `NO_TRANSFER` | Scalar conductance observations and vector rigidity constraints have different boundary spaces and ranks. |
| Matching Gram matrices determines every direct-motion class | `NO_TRANSFER` | Reflection and unresolved relative height signs remain. The #23 support gives a concrete two-distance ambiguity. |
| #117 all-phase kernel preservation proves global rigidity | `NO_TRANSFER` | The statement concerns linearized constraints. The same nine-bar graph admits multiple finite realizations when external placement constraints are relaxed. |
| #23's 64 branches follow from a single Gram determinant | `NO_TRANSFER` | The multiplicity uses circle intersections, frame signs, uniform extension and a separate upper bound. |
| Positive shell density implies a positive-definite CAD fit | `NO_TRANSFER` | The concave example \(Y=(16,36,64)\) triggers CAD non-SPD refusal. |
| Balanced shell functional permits causal-order reconstruction | `NO_TRANSFER` | The constructed moment satisfies \(\tau=0\). |
| Cubic occurrence in \(r^3\) transfers Sharaf's complete root theorem | `NO_TRANSFER` | The shared operator is the tangent defect after cancellation. The full root problem has different predicates and quantifiers. |
| Verge discrete-gradient conservation certifies measured shell feasibility | `NO_TRANSFER` | No endpoint transition law or discrete conserved quantity is supplied by the observation problem. |
| Passing finite Python certificates automatically yields axiom-free Lean proofs | `NO_TRANSFER` | The analytic-to-computational bridge and proof terms remain separate obligations. |
| G1664 gains 408 completions under the same graph | `NO_TRANSFER` | The supplementary construction changes attachment vertices. |

---

# 12. Recommended unified Lean modules

## Priority 1 — `SimplexCompletion.lean`

**Expected value: highest.** This directly unifies two peer constructions with three local mathematical operators and creates a reusable certificate for missing-edge ambiguity and rank.

### Proposed contents

1. Exact squared-distance polarization in a signed or Euclidean bilinear form.
2. Reconstruction of the pinned triangular Gram matrix.
3. Two independent projection and squared-height calculations.
4. Division-cleared missing-edge polynomial.
5. Branch separation and squared Jacobian determinant.
6. Barycentric arm-row identity.
7. General tetrahedral edge-split determinant multiplier.
8. Explicit degeneration witnesses and orientation-sensitive reconstruction.

A rational, division-cleared core avoids hidden square-root assumptions.

Write

\[
d=\det G,\qquad
H_Z=dD_{AZ}-p_Z^T\operatorname{adj}(G)p_Z,
\]

\[
M=d(D_{AU}+D_{AV})
-2p_U^T\operatorname{adj}(G)p_V.
\]

Then the central polynomial certificate is

\[
\boxed{(dD_{UV}-M)^2=4H_UH_V.}
\]

The squared Jacobian identity reduces to

\[
\boxed{(\det J)^2=4096H_UH_V.}
\]

These are particularly suitable for an integer arithmetic core after clearing the factors of two in the polarization vectors.

### Mandatory logical boundaries

- Require \(d>0\) for a genuine nondegenerate Euclidean base.
- Separate \(H_Z=0\), \(H_Z>0\) and \(H_Z<0\).
- Establish the algebraic identities independently of real-root existence.
- Supply square-root witnesses or an explicit ordered-real construction for a full existence statement.
- Preserve orientation signs explicitly.
- State the compatible pinned-chart hypotheses in the determinant theorem.
- Require positive barycentric coefficients only when invoking the physical arm-weight construction.

### Acceptance corpus

| Test | Required result |
|---|---|
| #117 actual geometry | Missing squared distances \(0,2\), determinant magnitude \(256/9\) |
| #23 support | Missing squared distances \(17,41\), determinant magnitude \(169344000000\) |
| Flat base | Reject inverse recovery |
| Zero height | Detect singularity |
| Deleted CAD direction | Return ambiguity |
| Vanishing endpoint barycentric coefficient | Detect split-rank degeneration |
| Simultaneous reflection | Preserve distance polynomial, change orientation data |
| Signed external barycentric point | Permit algebraic identity, refuse unsupported positive-arm interpretation |

The next substantive theorem is the exact determinant multiplier together with the binary completion polynomial. It quantitatively explains how a locally regular split can coexist with finitely distinct global configurations.

## Priority 2 — `ConcaveShellEnvelope.lean`

**Expected value: high.** This converts gravity's hand-written feasibility theorem into an exact certificate with a new minimal-tolerance result.

### Proposed theorem

Take ordered rational \(X_0=0<X_1<\dots<X_n\), intervals \([L_i,U_i]\) and a fixed origin \(L_0=U_0=0\).

Define \(\kappa_0=0\) and \(\kappa_i=1\) elsewhere. Introduce uniform vertical tolerance \(\epsilon\ge0\):

\[
L_i^\epsilon=L_i-\kappa_i\epsilon,
\qquad
U_i^\epsilon=U_i+\kappa_i\epsilon.
\]

For \(i<j<k\), write

\[
w_{ijk}=\frac{X_j-X_i}{X_k-X_i}.
\]

The exact minimum tolerance admitting a nondecreasing concave extension is

\[
\boxed{
\epsilon_*=
\max\left\{
0,\
\max_{\substack{i\le j\\j>0}}
\frac{L_i-U_j}{\kappa_i+\kappa_j},\
\max_{i<j<k}
\frac{(1-w_{ijk})L_i+w_{ijk}L_k-U_j}
{(1-w_{ijk})\kappa_i+w_{ijk}\kappa_k+\kappa_j}
\right\}.
}
\]

### Proof mechanism

The submitted envelope theorem says every earlier lower observation and every lower chord must be below the corresponding upper observation.

Substitute the widened intervals. Each inequality becomes a linear lower bound on \(\epsilon\). Their maximum is necessary. At that maximum all inequalities hold, and the constructive concave envelope supplies sufficiency.

The origin remains fixed. Chords touching the origin therefore have a different denominator from interior chords.

### Independent validation

I compared this formula with an independently constructed exact rational LP vertex enumerator for 68 three-ring interval problems.

| Input, including fixed origin | Exact minimum tolerance |
|---|---:|
| \((0,16,25,64)\) | \(51/26\) |
| \((0,0,9,9)\) | \(1\) |
| \((0,-1,0,0)\) | \(1\) |
| 65 seeded interval cases | 65/65 agreement |

**Total: 68/68 exact agreements.**

The second example catches the incorrect shortcut of dividing every chord defect by two. The origin is fixed, so that shortcut gives the wrong answer.

This theorem quantifies the smallest vertical correction in transformed mass coordinates. Conversion to observational velocity uncertainty is a distinct nonlinear optimization and must retain gravity's own hypotheses.

The same module can expose the verified identities

\[
L=-C\Delta_{\rm CAD},
\qquad
\mathcal V=\frac{L^2}{ab(a+b)},
\qquad
\Delta_{13}=4(a+b)L,
\]

and the conditional Sharaf cubic supporting-line bound.

---

# 13. Independent execution receipt

The actual cross-operator harness used inspected local exact arithmetic from:

- `astra-w1-math0/packages/graph-rayleigh-lean/test_rayleigh.py`
- `astra-w1-continuum/packages/causal-gram/verify_causal_gram.py`
- `astra-w2b-cad-cert/cad.py`
- `astra-m3-physcompiler/phys/infer.py`
- `astra-w1-continuum/expedition-synthesis/portal78_homotopy_bregman_bridge.py`, specifically the unchanged `cubic_bregman_div` function.

The local math0, continuum and CAD Python source hashes matched their respective receipts.

The in-memory braid harness ran in all three isolated modes:

| Mode | Result |
|---|---|
| `python3 -I -B` | PASS |
| `python3 -I -O -B` | PASS |
| `python3 -I -B -W error` | PASS |

All three emitted identical stdout SHA-256:

`899277d8e051ab780267912dc1335813914d6fdcce13f9485a48c615e7a994c7`

The checks covered the two actual five-point configurations, metric underdetermination, the math0 extremal classification instance, the split determinant, the three synthetic shell cases, the rounded NGC1003 witness, the cubic identity and 89 additional nondegenerate determinant examples.

The separate LP comparison covered 68 exact interval instances.

These are independent audit results for the derived identities. They confer no new Lean theorem count or upstream R4/R5 certification.

All computational work stayed read-only. Local Python arithmetic used isolated bytecode-disabled execution with CUDA hidden and a 185,000 KiB virtual-memory ceiling on the main arithmetic processes. No Lean process, repository build, installation, checkout, verifier regeneration, external submission or pool lock was used. Aggregate peak RSS was not independently instrumented.

---

# 14. Final disposition

| Order | PR | Required action |
|---:|---|---|
| 1 | **incentre-lattices#117** | Restore the bulk-equality hypothesis in the summary. Preserve the distinction between standalone dossier evidence and registered CI. |
| 2 | **rigid-realizations#23** | Restrict the rounded uniform estimate to compatible scheduled scales, correct the scale comment and retain mathematical-review status. |
| 3 | **gravity#33** | Fix directed rounding and strict decision handling. Strengthen independent witness admissibility checks and add boundary mutations. |

The most consequential mathematical finding is the exact shared \(K_5-e\) completion problem. The nine-bar lattice and the tetrahedral-chain support supply complementary test cases for a single formal theorem linking squared-distance inversion, branch multiplicity, orientation and Jacobian regularity.

**Recommended next research allocation:** prioritize `SimplexCompletion.lean`, followed by the exact concave-envelope tolerance certificate. Both have concrete receiving-side predictions, independently checked rational witnesses, explicit failure conditions and identifiable formalization obligations.

**Wave 3E disposition:** two conditional merge recommendations, one decision-rule repair required, two genuine cross-domain operator transfers, and no N2 priority promotion.