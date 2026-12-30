# Literature verification for the spin-½ Heisenberg certificates

**Checked 2026-12-30.** The main correction concerns square-lattice priority. A paper about the sign problem contains **certified energy lower bounds** for the same Hamiltonian. Its latest version explicitly interpolates between couplings. The five new lower endpoints improve the corresponding prior bounds found here. A claim to be first at all five couplings is untenable.

## Scope and evidence

The reference Hamiltonian is $H=\sum_{\{i,j\}}J_{ij}\mathbf S_i\cdot\mathbf S_j$, $S^\alpha=\sigma^\alpha/2$, with $J_1=1$, zero field, and each undirected pair counted once. Write $g=J_2/J_1$ and $e=\lim E_0/N$. A singlet gives −3/4 and a triplet +1/4. Divide a raw Pauli-dot energy by four. Multiply a per-bond energy by the number of bonds per site for the same bond set. Coupling weights stay inside the sum. Larger lower endpoints are stronger.

| Geometry | Sites per cell | Undirected bonds per cell | Per-site conversion |
|---|---:|---|---|
| Square | 1 | 2 axial, 2 diagonal | $2\langle S_i\cdot S_j\rangle_{\rm axial}+2g\langle S_i\cdot S_j\rangle_{\rm diag}$ |
| Triangular | 1 | 3 nearest | $3e_{\rm bond}$ |
| Kagome | 3 | 6 nearest | $E_{\rm cell}/3=2e_{\rm bond}$ |
| Chain | 1 | 1 nearest, 1 next-nearest | $e_{\rm NN}+g e_{\rm NNN}$ |

**Evidence labels.** R denotes a separate exact reconstruction in this audit. E denotes a source reporting an analytic proof, exact arithmetic or a controlled numerical enclosure. F denotes a numerical lower-bound computation with no independently established rounding enclosure. P denotes a posted claim whose arithmetic was not replayed. V denotes an upper bound or variational result. An estimate is marked ≈. TL means thermodynamic limit. Only the six square rows explicitly marked R below were independently recomputed among external results. A rational-looking decimal alone does not establish an exact proof.

I checked the snapshot's `PRIOR_ART_HEISENBERG_LTI.md`, especially lines 10–20, 38–48, 50–84 and 86–145, against public records, papers and posted descriptions. A search can establish a counterexample to priority. It cannot establish that every earlier result has been found.

## Square lattice with diagonal frustration

### Certified bounds hidden in a sign-problem paper

Goel's [first version, 21 December](https://doi.org/10.5281/zenodo.25504226), [second version, 23 December](https://doi.org/10.5281/zenodo.25563872) and [third version, 30 December](https://doi.org/10.5281/zenodo.25774407) have the same six square rows. The first two predate the audit day. In [the current paper](https://zenodo.org/records/25774407/files/qmc_sign_problem_lower_bounds_v3.pdf), Eq. (6) has the factor 1/4 on Pauli products. Table 1, p. 11 gives **$e_{\rm And}$** per spin in units of $J_1$. The positive cost column $c=e_{\rm And}+(1+g)/2$ is a different quantity. Appendix A, pp. 14–16 gives the weights. In version 2 see Theorem 2(iii), Table 1 and Appendix A(4).

| $g$ | Axial interior, boundary | Diagonal interior, boundary | TL $e_{\rm And}$ | R, positive leading minors |
|---:|---|---|---:|---:|
| 0.40 | 0.40, 0.05 | 0.25, 0.25 | −0.5714 | 126/126 |
| 0.50 | 0.34, 0.08 | 0.25, 0.25 | −0.5563 | 126/126 |
| 0.60 | 0.34, 0.08 | 0.35, 0.15 | −0.5453 | 126/126 |
| 0.65 | 0.34, 0.08 | 0.35, 0.15 | −0.5623 | 126/126 |
| 0.70 | 0.34, 0.08 | 0.35, 0.15 | −0.5922 | 126/126 |
| 1.00 | 0.28, 0.11 | 0.45, 0.05 | −0.7962 | 126/126 |

[Independent calculation](prior_square_exact.py) from the paper's weights. One translated 3×3 square per site gives $2w_{1c}+4w_{1b}=2w_{2c}+2w_{2b}=1$. The four direction totals were checked separately, including the factor $g$ on both diagonals. On the five-up sector of nine spins, the matrix $40000(K-e_{\rm And}I)$ is integral. Fraction-free elimination with exact division gave all positive leading principal minors. Each spin multiplet contains $m=1/2$, so the result holds on the full block. Summing translates gives $H\ge N e_{\rm And}I$. This reproduces the printed thresholds independently of the source's arithmetic. [Base](prior_square.base.log), [optimized](prior_square.opt.log) and [warnings-as-errors](prior_square.warn.log) outputs share SHA-256 `f4b66950479d62ec94f6aea84ff109bba3c8cb79acfcd1ef1ed649112ec0028e`.

**Two additional couplings.** Remark 2 of version 3, p. 10, gives the line between the star at zero and the 0.40 row and the lines between tabulated points. For any finite system, the energy is the infimum of affine functions of $g$, hence concave. This inequality survives the TL. The cost shift $(1+g)/2$ is affine, so it cancels on interpolation. The cost becomes positive near 0.27. The energy inequality also holds at 0.25.

- At $g=1/4$ the line gives $(3/8)(-0.75)+(5/8)(-0.5714)=-0.638375$. For the star, coupling the central spin ½ to total outer spin 2 gives a minimum −3/2. Each bond occurs twice. See also [Anderson, 1951](https://doi.org/10.1103/PhysRev.83.1260).
- At $g=11/20$ the midpoint of 0.50 and 0.60 gives $(-0.5563-0.5453)/2=-0.5508$.

These are evaluations of published inequalities. Neither number appears as a separate row in Table 1.

### Other TL evidence and comparisons

| Source | Scope and conclusion |
|---|---|
| [Goel, Zenodo 25586773](https://doi.org/10.5281/zenodo.25586773), Eq. (1.1), §4.2, p. 15 and §5.1. [Earlier text](https://hexagonmath.org/pdf/2612.01807v1) | E. The square has $2N$ axial and $2N$ diagonal bonds with $S=\sigma/2$. A 3×3 translated operator gives −0.5318, refined to **−0.531764**, at $h=300429/524288=0.5730228424\ldots$. This is a separate coupling. The order theorem's range $g\le 1/20000$ does not delimit the energy argument. The strip line $e(g)\le-0.6679209412+0.4061558609g$ is an upper bound. |
| [Henry, Zenodo 25526038](https://doi.org/10.5281/zenodo.25526038), Eq. (2), Remark 5.3 | F. A 12-site square cross at $g=1/2$ gives **−0.541429** per site. The author explicitly separates this numerical diagonalization from the exact results. The candidate improves it by 0.0312946. |
| [Patel, Zenodo 25023397](https://doi.org/10.5281/zenodo.25023397), abstract and main theorem | E, $g=0$. With $2L^2$ bonds and $S=\sigma/2$, the interval is $[-135774881/200000000,-666485499/10^9]=[-0.678874405,-0.666485499]$ per site. A separate reflection-positivity argument transfers the 6×6 result to the TL. |
| [Zenodo 25646585](https://doi.org/10.5281/zenodo.25646585), §§3–4 | $g=0$, same spin and site units. V, $e_0\le-0.664482670255$. The number 0.0832041 concerns squared staggered magnetization. The lower endpoint −151269929/165888000 is for a modified cluster observable. |
| [Tarrach and Valentí, PRB 41, 9611](https://doi.org/10.1103/PhysRevB.41.9611) | The abstract confirms a 2D spin-½ partition method. Full text unavailable in this check. No numerical value, coupling or unit conversion inferred. |

For illustration, one can combine different papers by the same concavity argument. Using the Patel value at zero and the 0.40 row gives **−0.611702901875** at 0.25. Combining 0.40 and $h$ gives $-31097373377/56696125000$ at 0.50 and $-30447977153/56696125000$ at 0.55. Combining $h$ and 0.65 gives $-27366166177/50447750000$ at 0.60. These are derived comparisons conditional on the cited E claims. All remain weaker than the supplied certificates. The conclusions about priority already follow from the six reconstructed rows and the elementary star.

### Numerical periodic-lattice results

I checked [Wang et al., PRX 14, 031006 (2024)](https://doi.org/10.1103/PhysRevX.14.031006), Eq. (14) and Tables IX, XII and XIII, against [arXiv 2310.05844](https://arxiv.org/pdf/2310.05844). I also checked [Wang et al., SciPost Phys. 21, 074 (2026)](https://doi.org/10.21468/SciPostPhys.21.3.074), Eq. (17) and Tables 10 and 12, against [arXiv 2604.01555](https://arxiv.org/pdf/2604.01555), Eq. (4.4). Both put $1/4$ in front of the Pauli product, count the two axes and both diagonals once, and use energy per spin. These F columns are for **periodic 10×10** lattices. The original PRX precision is retained. The 2026 column is the newer relaxation.

| $g$ | 2024 SDP | 2026 SDP | Supplied best minus 2026 |
|---:|---:|---:|---:|
| 0 | −0.68003093 | −0.674768 | −0.0195998 |
| 0.20 | −0.60308301 | −0.599399 | — |
| 0.25 | no row | no row | — |
| 0.40 | −0.53747136 | −0.534018 | — |
| 0.45 | −0.52464206 | −0.521091 | — |
| 0.50 | −0.51462802 | −0.510813 | +0.0006786 |
| 0.55 | −0.50930924 | −0.504854 | +0.0003205 |
| 0.60 | −0.51136063 | −0.505984 | +0.0015934 |
| 0.80 | −0.59945283 | −0.593420 | — |
| 1 | −0.72475248 | −0.717637 | −0.0521991 |

At $g=0$, Table 10 also reports −0.674580 for 16×16. At 0.50, PRX Table XII gives −0.51398956 for 8×8. The [surviving DataCite concept record 24872070](https://api.datacite.org/dois/10.5281/zenodo.24872070) describes $E_0/64>-257/500=-0.514$ on that **fixed** 8×8 torus. [Version 24872071](https://zenodo.org/records/24872071) returned 410 from the record API and 404 from DataCite. A finite-torus result alone gives no TL inequality. The candidate's embedded clusters also give a lower bound on 10×10, which permits the differences above. They are differences from printed numbers, with no certification of solver error.

### Priority decision

| $g$ | Supplied | Prior square TL from Table 1 or Remark 2 | Gain | Directly tabulated before? |
|---:|---:|---:|---:|---|
| 0.25 | −0.5906016 | −0.638375 | +0.0477734 | No separate row found |
| 0.50 | −0.5101344 | −0.5563 | +0.0461656 | Yes |
| 0.55 | −0.5045335 | −0.5508 | +0.0462665 | No separate row found |
| 0.60 | −0.5043906 | −0.5453 | +0.0409094 | Yes |
| 1 | −0.7698361 | −0.7962 | +0.0263639 | Yes |

The baseline in this table is the reproducible single-paper comparison. The 0.25 gain over the stronger Patel-based interpolation is 0.021101301875. The earlier exact plaquette formula $\min(-1+g/2,-3g/2)$ gives −0.875, −0.75, −0.825, −0.9 and −1.5. Even simple decompositions therefore counsel against a literal claim that no rigorous bound exists.

**N1 as a first rigorous TL number fails for three printed points.** At 0.25 and 0.55 only the narrower claim of no separate row found survives. I count directly evaluable published lines as prior bounds. Under the snapshot's own three-way definitions, all five are **N2 relative to the search**, with explicit qualifications for interpolation. None is N0. No equal or stronger exact or numerical TL result for these five couplings was located. There is no claim of global optimality or method priority.

## Triangular lattice

| Source | Normalization and result |
|---|---|
| [McBee, Zenodo 25643657](https://doi.org/10.5281/zenodo.25643657), 25 December, abstract and Eq. (1) | E. $S=\sigma/2,\ J=1,\ N=L^2,\ 3N$ bonds. The 13-site star gives $[-5967/10000,-3/8]$ **per site**. Its lower endpoint per bond is −0.1989. The supplied −0.58359 is stronger by 0.01311 per site. |
| [Henry, Zenodo 25526038](https://doi.org/10.5281/zenodo.25526038), 22 December, Eq. (2), Theorem 5.1 and Remark 5.3 | E. Spin ½ with $J=1$, three bonds per site. One wheel per site, $2w_s+2w_r=1$. Analytic $(2\sqrt5-7)/4\simeq-0.63196601125$. The rational verification threshold is −6319661/10000000. F, 13-site numerical value −0.607940. |
| [Su, Zenodo 25750641](https://doi.org/10.5281/zenodo.25750641), 29 December, [earlier version](https://doi.org/10.5281/zenodo.25445809) | E. Eq. (3) counts each pair once with $S_i^2=3/4$. At $j_2=j_3=0$ the same wheel value holds on all sufficiently large tori. The reported −0.582992 is for triangular $j_2=1/8$, a different problem. |
| [Patel, Zenodo 25027064](https://doi.org/10.5281/zenodo.25027064), 9 December, §1, Theorem 1, [companion text](https://github.com/ronak14p/triangular-lattice-heisenberg-ground-state-energy) | E. $S=\sigma/2,\ J=1$. Three positive bond directions. The 18-site lower certificate gives $-584281/10^6<e<-5350541/10^7$ per site. The per-bond lower endpoint is −584281/3000000. The supplied lower bound improves the site endpoint by 0.000691. |
| [Goel, Table 1 and Appendix A](https://doi.org/10.5281/zenodo.25774407) | E. Same isotropic Hamiltonian. Per-site grid value −0.6342 and optimized analytic wheel as above. |
| [Posted 27 December](https://github.com/lefttosolve2/open-math-agents/pull/382472), [changed files](https://github.com/lefttosolve2/open-math-agents/pull/382472/files) | P. The proof description counts three directions once at unit exchange and identifies the cluster expectation as energy per site. Declared TL interval [−0.568440, −0.546905], with numerical error accounting. |
| [Posted 26 December](https://github.com/lefttosolve2/open-math-agents/pull/380058), [changed files](https://github.com/lefttosolve2/open-math-agents/pull/380058/files) | P. Explicit $S=\sigma/2,\ J=1$ and infinite-lattice energy per site. Declared [−0.568445, −0.546894]. The reported local lower output is −0.5684431. |
| [Posted 30 December](https://github.com/lefttosolve2/open-math-agents/pull/408042) and [29 December](https://github.com/lefttosolve2/open-math-agents/pull/402886) | P. Same nearest-neighbor spin-½ TL site target. Declared [−0.5925, −0.4727] and [−0.594, −0.472]. |

**Triangular N0 under the snapshot's posted-claim rule.** The declared −0.568440 exceeds −0.583590 by 0.015150. The two stronger postings are related work and were not independently replayed. The submitted result improves every comparable triangular Zenodo result located here. A Zenodo-only comparison would support an improvement over −0.584281, with no basis for calling it the first rigorous lower bound. The existence of −0.5967 alone cannot justify N0.

## Kagome lattice

All kagome rows below refer to nearest-neighbor spin ½ with $J=1$ after conversion, $N=3L^2$, $6L^2$ undirected bonds and energy per site. Three is the number of sites in a primitive cell. Two is the number of bonds per site.

| Source | Result and verification scope |
|---|---|
| [Zenodo 25721159](https://doi.org/10.5281/zenodo.25721159), 28 December, archive `certificate/README.md` and `claim.json` | E. Explicit $S=\sigma/2,\ E_0/(3L^2)$. The 19-site certificate reports [−11297/25000, −3/8] = [−0.45188, −0.375]. |
| [McBee, Zenodo 25645573](https://doi.org/10.5281/zenodo.25645573), 25 December, abstract | E. Explicit $S=\sigma/2$ and $E_0/(3L^2)$. The 16-site result is [−4531/10000, −3/8]. |
| [Patel, Zenodo 25025685](https://doi.org/10.5281/zenodo.25025685), 9 December, Eq. (1) and Theorem 1.1 | E. $\sum P_{ij}/(6L^2)-I/2=H/(3L^2)$. The 19-site lower endpoint is **−7588503/16777216** ≈ −0.452310026. Upper −4266797/10000000. |
| [Marchesi, Zenodo 25262294](https://doi.org/10.5281/zenodo.25262294), 16 December, Eq. (1) and abstract | Per-site spin-dot lower results −0.453345290336 at 19 and −0.452432292647 at 21 sites. The paper reports exact rational coefficient cancellation and numerical eigenvector and invariance residuals. I have not established rigorous exclusion of a lower eigenvalue from these residuals. |
| [Marchesi, Zenodo 25214331](https://doi.org/10.5281/zenodo.25214331), 14 December, Table II | Kagome comparison rows −0.500000, −0.466767, −0.466471, −0.459421 and −0.457469. Treat as numerical for this review. The headline −0.539668116433 is for 3D pyrochlore. |
| [Pullagurla, Zenodo 24618645](https://doi.org/10.5281/zenodo.24618645), 28 November, §1, Theorem 1 | E. $S_i\cdot S_j=\sigma_i\cdot\sigma_j/4$. Kagome **−46453/100000**, 12 sites. The title's **−54599/100000** concerns pyrochlore with three bonds per site. |
| [Henry, Zenodo 25526038](https://doi.org/10.5281/zenodo.25526038), Prop. 5.2 | E. One star per three sites, $w_h+2w_o=1$, already converted to **−4669/10000** per site. The additional pair terms cancel. |
| [Goel, Table 1](https://doi.org/10.5281/zenodo.25774407) | E. The kagome isotropic star gives −0.4729 per site. The positive 0.0271 is a different observable. |
| [Misguich and Bernu, PRB 71, 014417](https://doi.org/10.1103/PhysRevB.71.014417), [Eq. (1) and note 29](https://arxiv.org/pdf/cond-mat/0407277) | F for this comparison. The 24-site result uses $H=2\sum S_i\cdot S_j$. Divide −0.909952 by **two**, obtaining −0.454976. |
| [Raikos, Capponi and Alet, arXiv 2602.12998](https://arxiv.org/pdf/2602.12998), Eq. (1) and Appendix D, Eq. (D8) | F. At zero field the 29-site cluster gives −0.47519361 per site. |
| [27 December](https://github.com/lefttosolve2/open-math-agents/pull/382474), [25 December](https://github.com/lefttosolve2/open-math-agents/pull/359114), [23 December](https://github.com/lefttosolve2/open-math-agents/pull/344906) | P. Site lower endpoints −0.446080, −0.446095 and −0.449032265. The [first description](https://github.com/lefttosolve2/open-math-agents/pull/382474/files) describes error bounds. The [integer calculation](https://github.com/lefttosolve2/open-math-agents/pull/344906/files) uses mean swap minus 1/2 and declares a conservative endpoint. |

**Kagome N0.** The 19-site record 25721159 alone improves −0.4577195 by 0.0058395. The strongest declared posting listed improves it by 0.0116395. The conclusion holds without relying on the postings.

## Square at zero diagonal coupling and the chains

| Source | Normalization, value and relevance |
|---|---|
| [Square, 30 December](https://github.com/lefttosolve2/open-math-agents/pull/411108), [29 December](https://github.com/lefttosolve2/open-math-agents/pull/406080), [23 December](https://github.com/lefttosolve2/open-math-agents/pull/344543) | P. Nearest-neighbor spin ½, $J=1$, two bonds per site. TL intervals [−0.6735290, −0.669154570], [−0.6735306, −0.6691545], [−0.673596411, −1/2]. The first and third proof descriptions specify the site target. The strongest lower endpoint improves −0.6943678 by 0.0208388. **N0** independently follows from Zenodo 25023397, a gain of 0.015493395. |
| [Bethe–Hulthén value, spin-½ chain](https://alps.comp-phys.org/tutorials/dmrg/dmrg02/) | E. One nearest bond per site in the TL. With no additive shift, $e_0/J=1/4-\ln2=-0.4431471805599\ldots$, above both −0.4473968 and −0.4563867. **N0**. |
| [Mikeska and Kolezhuk, One-Dimensional Magnetism, pp. 17–18](https://www.itp.uni-hannover.de/fileadmin/itp/emeritus/mikeska/springer040608.pdf) | E. At $J_2/J_1=1/2$, $\frac14\sum_i[(\mathbf S_i+\mathbf S_{i+1}+\mathbf S_{i+2})^2-9/4]$ has lower endpoint −3/8 per site, attained by alternating singlets. **N0**, equality. For the nearest-neighbor chain the shifted value −ln 2 differs by 1/4 from the convention used here. |
| [Kull, Schuch, Dive and Navascués, PRX 14, 021008](https://doi.org/10.1103/PhysRevX.14.021008), [text, Table I and Appendix B](https://arxiv.org/pdf/2212.03014) | F. The frustrated example has chain couplings (4.15, 1), so divide its energies by 4.15 for unit $J_1$. The square results are Heisenberg at $g=0$ and XX, with errors plotted in Fig. 9. No numerical frustrated square result inferred. |
| [Barthel and Hübener, PRL 108, 200404](https://doi.org/10.1103/PhysRevLett.108.200404), [Eq. (13) and Fig. 2](https://arxiv.org/pdf/1106.4966) | F. Nearest-neighbor XXZ in spin units. Isotropy is $J_z=1$. The 2D square figure supplies no tabulated value used here. No kagome comparison. |
| [arXiv 2607.14755](https://arxiv.org/pdf/2607.14755), Eq. (33) and Fig. 8 | F. Periodic nearest-neighbor chain, $H=\sum S_i\cdot S_{i+1}$. The example near −3.805 is total energy at $N=9$, about −0.42278 per site, outside TL comparisons. |

The seven specified Zenodo records are primarily about the two-dimensional lattices or pyrochlore. The chain normalizations above follow from independent spin-chain references.

## Other sources screened for the same claim

| Source | Convention and reason for exclusion from the TL lower comparison |
|---|---|
| [Nomura and Imada, PRX 11, 031034, Table II](https://doi.org/10.1103/PhysRevX.11.031034) | Square, spin-dot per site, $g=1/2$. The −0.497629(1) entry is a 10×10 variational estimate. |
| [Gong et al., arXiv 1311.5962](https://arxiv.org/pdf/1311.5962) and [arXiv 1806.07031](https://arxiv.org/pdf/1806.07031) | Square spin-dot energies per site at $g=0.50,0.55$. TL estimates (−0.4968, −0.4863) and (−0.4966(1), −0.4861(1)). At 0.50, 10×10, the former's Table I gives −0.495530 before and −0.4988 after extrapolation. |
| [arXiv 2601.20189](https://arxiv.org/pdf/2601.20189) and [arXiv 2611.03241](https://arxiv.org/pdf/2611.03241), Eq. (25) | Square $g=0$, per spin with unit exchange. ≈ −0.669441857(7) from extrapolation and V, −0.668047, respectively. |
| [arXiv 2406.18474](https://arxiv.org/pdf/2406.18474), [Zenodo 24723156](https://doi.org/10.5281/zenodo.24723156), [arXiv 2609.08768](https://arxiv.org/pdf/2609.08768) | Square spin-½ $J_1,J_2$ exchange. Finite periodic simulation, open 64/100/144-site variational data, and TL perturbation and coupled-cluster estimates, respectively. No comparable certified TL lower value. |
| [arXiv 2507.03137](https://arxiv.org/pdf/2507.03137), [Zenodo 25614150](https://doi.org/10.5281/zenodo.25614150) and [associated XXZ text](https://hexagonmath.org/pdf/2612.07367v1) | The first studies a frustrated **bilayer** with interlayer exchanges. The latter concerns order in anisotropic square exchange with isotropy at $\eta=1$. No lower endpoint at the five specified isotropic couplings was located. |
| [arXiv 2512.20326](https://arxiv.org/pdf/2512.20326) and [arXiv 2605.06784](https://arxiv.org/pdf/2605.06784) | In the first, $H_{\rm cut}=\lvert E\rvert I/4-H$ on an unweighted graph. A lower bound on its maximum gives an upper bound on the spin minimum. The second concerns classical spins. |
| [arXiv 2605.30663](https://arxiv.org/pdf/2605.30663), [arXiv 2612.41417](https://arxiv.org/pdf/2612.41417), [arXiv 2605.17420](https://arxiv.org/pdf/2605.17420) | A staggered-field comparison, an entanglement witness, and thermal observables, respectively. No matching zero-field ground-energy lower number extracted. |
| [arXiv 2601.07800](https://arxiv.org/pdf/2601.07800), [Zenodo 25643651](https://doi.org/10.5281/zenodo.25643651), [Zenodo 25769247](https://doi.org/10.5281/zenodo.25769247) | The first two concern 3D pyrochlore at $J=1$, spin ½, per site. The first gives −0.549832(8), the second [−3/4, −0.4712161]. The third gives −3/8 for a Shastry–Sutherland dimer phase through 30/47, a different bond pattern. |

## Search record and limits

The [query ledger](literature/query_receipts.tsv) records the public request URLs, response status, saved-file checksums and available result counts. The numerical entries above come from inspected sources. A title match by itself was a screening lead. Short searches included the following.

- [Zenodo](https://zenodo.org/api/records?q=title%3AHeisenberg%20AND%20antiferromagnet%20AND%20certified&size=20) with combinations of Heisenberg, square, triangular, kagome, certified, Anderson, sign problem, J1-J2, energy, lower bound and lower bounds. I followed version links and inspected PDFs or archive text for the numerical comparisons.
- [DataCite](https://api.datacite.org/dois?query=Heisenberg%20AND%20%22Anderson%22%20AND%20square%20AND%20publicationYear%3A2026) with 2024–2026 filters, title searches, DOI lookups, a 2026 Anderson/square query, and separate searches for the Zenodo and arXiv prefixes. The 2026-only search and version checks matter because titles changed.
- [arXiv](https://export.arxiv.org/api/query?search_query=all%3AHeisenberg%20AND%20all%3A%22lower%20bound%22%20AND%20all%3Asquare&max_results=25&sortBy=submittedDate&sortOrder=descending) with square, J1-J2, thermodynamic limit, lower bound(s), semidefinite, frustrated, kagome and triangular. I also searched indexed full text for square and triangular energy bounds, checked journal PDFs and inspected the public postings cited by the submission.
- Initial broad API calls included timeouts, a rate-limit response and rejected query formats. Shorter targeted calls and direct record retrieval succeeded for the numerical comparisons. Pagination, incomplete indexing and unavailable full texts limit the negative search conclusion. The search cutoff leaves later revisions and formal acceptance outside the review.
