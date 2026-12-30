## Spin benchmarks and normalization

All energies below use one copy of each undirected bond, \(S=\sigma/2\), unit nearest-neighbor coupling and division by the number of sites. Retrieval times in this section are **UTC on 2026-12-29**. Decimals in the literature tables retain the sources' precision. Values read from plots carry an approximation sign. Published numerical diagonalizations and optimizations provide useful comparisons, but their last printed digit need not be an outward rounding. None of the external certificates or estimates enters the exact verifier.

### Thermodynamic comparisons

| System | Lower bounds and method | Independent upper bounds and estimates |
|---|---|---|
| Square | R. Patel, [square-lattice preprint, Thms. 1.1 and 2.1](https://avonlabs.com/papers/square-lattice-heisenberg-energy-bound/square-lattice-heisenberg-energy-bound.pdf), 21:39:43, gives \(-135774881/200000000=-0.678874405\) using a \(6\times6\) periodic square and a transfer inequality. | N. Chadha et al., [Eq. (25)](https://arxiv.org/pdf/2611.03241#page=6), 21:39:43, report the strip-state upper bound \(-0.668047\). A. W. Sandvik's QMC extrapolations are \(-0.669437(5)\) in [Phys. Rev. B **56**, 11678 (1997), abstract](https://arxiv.org/abs/cond-mat/9707123) and \(-0.669441857(7)\) in the [2026 update, abstract](https://arxiv.org/pdf/2601.20189#page=1), both 21:36:30. |
| Kagome | G. Misguich and B. Bernu, [Eq. (1), Fig. 2 and note 29](https://arxiv.org/pdf/cond-mat/0407277#page=6), 21:36:30 and 21:41:50, report \(-0.909952\) with exchange 2, giving **\(-0.454976\)** here for 24 sites. A. Raikos, S. Capponi and F. Alet, [Phys. Rev. B **114**, 074410 (2026), Eqs. (D7)–(D8)](https://arxiv.org/pdf/2602.12998#page=14), 21:42:04, give \(-0.47519361\) for 29 sites. R. Patel, [kagome preprint, Thm. 1.1](https://avonlabs.com/papers/kagome-heisenberg-energy-bound/kagome-heisenberg-energy-bound.pdf), 21:37:45, reports \(-7588503/16777216\) with a 19-site operator. | S. Yan, D. A. Huse and S. R. White, [Science **332**, 1173 (2011), p. 4 of the preprint](https://arxiv.org/pdf/1011.6114#page=4), 21:40:41, report \(e_0<-0.4332\) from a 576-site tile. S. Depenbrock, I. P. McCulloch and U. Schollwöck, [Phys. Rev. Lett. **109**, 067201 (2012), Fig. 1 and text](https://arxiv.org/pdf/1205.4858#page=2), 21:36:12, give the DMRG estimate \(-0.4386(5)\). |
| Triangular | C. K. Majumdar and B. S. Shastry, [Philos. Mag. **33**, 685 (1976), Eq. (9)](https://physics-legacy.pbsci.ucsc.edu/~sriram/papers/paper_4.pdf#page=2), 21:40:16, give \(-0.68634\) for a centered hexagon. M. Su, [weighted seven-site preprint, abstract and Thm. 5](https://aixiv.online/pdf/2612.07486), 21:37:16, gives \(-(7-2\sqrt5)/4\). R. Patel, [triangular-lattice preprint, Thm. 1](https://avonlabs.com/papers/triangular-lattice-heisenberg-ground-state-energy/triangular-lattice-heisenberg-ground-state-energy.pdf), 21:37:45, reports \(e_0>-584281/1000000\) for an 18-site calculation. | Patel's same theorem gives \(e_0<-5350541/10000000\). J. Huang, X. Qian and M. Qin, [Fig. 5, Sec. III B](https://arxiv.org/pdf/2310.11774#page=4), 21:40:16, estimate \(-0.5503(8)\) by DMRG. |

The December 2026 preprints above are external claims, included to avoid overstating novelty. Their verification archives were not replayed here.

### Which square-lattice numbers are comparable?

In the cluster construction of P. W. Anderson, [Phys. Rev. **83**, 1260 (1951)](https://journals.aps.org/pr/abstract/10.1103/PhysRev.83.1260), 21:43:58, bond multiplicities matter. The two-site singlet has energy \(-3/4\) **per bond**. A direct independent-bond lower bound on a square lattice is therefore \(-3/2\) per site. A four-site open square has minimum \(-2\), since it couples two pairs of opposite spins through the dot product of their total spins. Each lattice bond belongs to two such squares, giving \(-1\) per site. The familiar \(-3/4\) comes from a five-site star with four bonds, minimum \(-3/2\) and bond multiplicity two.

* R. Tarrach and R. Valentí, [Phys. Rev. B **41**, 9611 (1990), p. 9612, Eqs. (12), (17) and note added in proof](https://diposit.ub.edu/server/api/core/bitstreams/974ca354-f189-4031-af46-ed6c6f54934b/content#page=2), 21:38:14, give \(-0.75\), \(-0.7421\), \(-0.7391\) and \(-0.7224\) for 5, 9, 8 and 13 sites. The scan prints \(+0.7158J\) for 18 sites. A positive lower bound contradicts the Néel trial state, so that line is excluded from comparisons.
* M. Qin, [Fig. 2](https://arxiv.org/pdf/2006.15608#page=2), 21:41:50, reports the open \(4\times4\) energy \(-9.189207\). Each horizontal or vertical bond is present in 12 translates. Uniform weighting thus gives approximately \(-0.76576725\) per site. This is the open-cluster comparison, distinct from a periodic \(4\times4\) calculation.
* T. Baumgratz and M. B. Plenio, [New J. Phys. **14**, 023027 (2012), Eqs. (33)–(34) and Table II](https://arxiv.org/pdf/1106.5275#page=10), 21:36:30, study a **chain**. Their \(-17.5021\) for 20 modes at \(J=1/2\) is a finite total energy.
* T. Barthel and R. Hübener, [Phys. Rev. Lett. **108**, 200404 (2012), Fig. 2](https://arxiv.org/pdf/1106.4966#page=4), 21:38:14, plot the infinite square-lattice SDP improvement over the \(5\times5\) Anderson bound. At \(J_z=1\) the red series gains roughly \(0.032\) per site, about \(0.022\) below the plotted \(16\times16\) QMC reference. This corresponds to roughly \(-0.692\).
* I. Kull, N. Schuch, B. Dive and M. Navascués, [Phys. Rev. X **14**, 021008 (2024), Appendix B, Figs. 8–9](https://arxiv.org/pdf/2212.03014#page=32), 21:38:14, plot \(E_{\rm QMC}-E_{\rm relax}\) relative to Sandvik (1997). Approximate errors read from the logarithmic axis are \(0.066\) for the nine-site locally translation-invariant square and \(0.033\) for the compressed 15-site triangular patch at \(D=3\), or energies near \(-0.736\) and \(-0.702\). Both patches belong to the square lattice. The two figure-only comparisons do not support an exact improvement test.

### Finite-periodic SDP, DMRG and VMC data

J. Wang et al., [Phys. Rev. X **14**, 031006 (2024), Eqs. (13)–(14), Tables IX, XI–XIII](https://arxiv.org/pdf/2310.05844#page=21), 21:34:48, 21:41:50 and 21:42:04, and J. Wang et al., [SciPost Phys. **21**, 074 (2026), Tables 10 and 12](https://arxiv.org/pdf/2604.01555v3#page=32), 21:35:34 and 21:35:48, present numerical bounds on **finite tori**. Here \(L\) is the side length. Dashes denote absent rows or columns. For the unfrustrated case the published lower values are

| \(L\) | 2024 | 2026 |
|---:|---:|---:|
| 4 | −0.70305078 | −0.701783 |
| 6 | −0.68317181 | −0.680886 |
| 8 | −0.67967080 | −0.676370 |
| 10 | −0.68003093 | −0.674768 |
| 12 | — | −0.674200 |
| 14 | — | −0.674548 |
| 16 | — | −0.674580 |

For \(g=J_2/J_1\), the two SDP columns and the last column use \(L=10\). The \(L=8\) VMC column and the DMRG and neural-state entries are from the 2024 tables.

| \(g\) | 2024 SDP | 2026 SDP | \(L=8\) VMC | \(L=10\) variational reference |
|---:|---:|---:|---:|---|
| 0.25 | — | — | — | — |
| 0.45 | −0.52464206 | −0.521091 | −0.51140 | −0.5110 DMRG |
| 0.50 | −0.51462802 | −0.510813 | −0.49906 | −0.4988 DMRG |
| 0.55 | −0.50930924 | −0.504854 | −0.48894 | −0.4880 DMRG |
| 0.60 | −0.51136063 | −0.505984 | — | −0.47604 neural state |
| 1.00 | −0.72475248 | −0.717637 | — | −0.69636 neural state |

J. Hasik, D. Poilblanc and F. Becca, [SciPost Phys. **10**, 012 (2021), Table II](https://arxiv.org/pdf/2009.02313#page=8), retrieved at 21:52:47, give infinite-lattice tensor-network estimates at bond dimension seven. Their extrapolation in environment dimension gives −0.573076 at 0.25, −0.508976 at 0.45 and −0.496289 at 0.50. The first two supply the reference column above.

For an independent finite-size comparison at \(g=1/4\), J. Richter and J. Schulenburg, [Eur. Phys. J. B **73**, 117 (2010), Table 1](https://arxiv.org/pdf/0909.3723#page=4), 21:36:18, give 40-site totals \(-25.46460260,-23.90046918,-22.42728643\) at \(g=0.1,0.2,0.3\). The minimum over states of an affine energy is concave. The chord from 0.2 to 0.3 and the continuation of the secant from 0.1 to 0.2 therefore place the 40-site energy per spin approximately in \([-0.579097,-0.577960]\) at \(1/4\), subject to rounding of the input data. This is derived from nearby finite points. No matching thermodynamic DMRG value was identified.

For bulk estimates, R. Haghshenas and D. N. Sheng, [text accompanying Fig. 7](https://arxiv.org/pdf/1711.07584#page=6), 21:40:16, report infinite PEPS energies \(-0.5088\) and \(-0.4964\) at 0.45 and 0.50. W.-Y. Liu et al., [Phys. Rev. B **103**, 235155 (2021), Fig. 6 and text](https://arxiv.org/pdf/1908.09359#page=6), 21:40:41, give \(-0.49635(5)\) at 0.50, comparing to DMRG \(-0.4968\) and variational Monte Carlo with one Lanczos step \(-0.4961\). The latter two are finite-size proxies. At 0.55, W.-Y. Liu et al., [Fig. 2(a)–(c)](https://arxiv.org/pdf/2009.01821#page=2), 21:40:16, report PEPS extrapolations around \(-0.4857\), with \(-0.4863\) on a circumference-12 DMRG cylinder.

### When a finite lower bound transfers

For \(0\le g\le1/2\) there is a useful comparison independent of the cluster calculation. Combine the transfer argument of Patel's square-lattice Thm. 2.1 with the crossing decomposition in Y. Zhang and N. Paul, [Eq. (3)](https://arxiv.org/pdf/2612.29534#page=2), 21:39:38. Between adjacent columns, the interaction is a sum over rows of

\[
(1-2g)\,\mathbf S_y\cdot\mathbf S'_y+
g(\mathbf S_y+\mathbf S_{y+1})\cdot(\mathbf S'_y+\mathbf S'_{y+1}).
\]

Rotate every odd column by \(\pi\) about the spin \(y\)-axis. Each crossing term in \(-H\) becomes \(A\otimes\overline A\) up to the order of the columns, after absorbing the square root of its nonnegative coefficient. The within-column Hamiltonian stays real and unchanged. In the ordered expansion of the thermal trace in crossing terms, label each interface by its list of times and operator indices. The single-column trace kernel \(W(s,t)\) is symmetric in its two lists because the insertions on both sides coincide. Odd columns give its conjugate. For fixed height and inverse temperature, bounded insertions and the simplex factorial make the kernel square integrable. Thus the width-\(m\) partition function for even \(m\ge4\) is \(\operatorname{Tr}[(WW^\dagger)^{m/2}]\). Nonnegative eigenvalues give \(Z_{km,h}\le Z_{m,h}^{\,k}\). Repeat vertically, take the zero-temperature limit, then \(k\to\infty\). The result is \(e_\infty(g)\ge E_0(L,L;g)/L^2\) for even \(L\ge4\).

Consequently a **verified** finite lower bound at these couplings would transfer. For example, the 2026 numerical SDP entries would suggest \(-0.674200,-0.521091,-0.510813\) for \(g=0,0.45,0.50\). The 2024 Table XI numerical diagonalizations at \(g=0.2,0.4,0.5\) give \(-0.599046,-0.529745,-0.503810\) on a \(6\times6\) torus. Using those rounded values and concavity gives further comparison levels \(-0.58172075,-0.5167775,-0.503810\) at \(g=0.25,0.45,0.50\). These are conditional numerical comparisons derived here. The cited tables do not establish exact rational enclosures for the printed decimals. The displayed crossing argument stops working above \(1/2\), where \(1-2g<0\).
