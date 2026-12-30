## Square-lattice Hubbard benchmarks

All energies here are per site in units of \(t\), with \(t'=0\), interaction \(U n_\uparrow n_\downarrow\), and the chemical-potential contribution removed. The finite-\(K\) column transcribes X. Han, [*Quantum Many-body Bootstrap*, Eqs. (3), (5), (8), Table 2 and §3.2](https://arxiv.org/pdf/2006.06002v2#page=5). The relaxation gives a thermodynamic lower bound in exact arithmetic. Its printed decimals are numerical results. The author explicitly warns that the \(K\to\infty\) fits have uncontrolled errors. For example, at \(U=8\) the fits give −0.54(2) and −0.77(3) for \(n=1\) and \(7/8\). Neither is a certified bound.

| \(U/t\) | \(n\) | Han \(K=7\) | Independent energy reference | Method and scope |
|---:|---:|---:|---:|:---|
| 0 | 1 | — | −1.621139 | Free band, infinite lattice |
| 0 | 7/8 | — | −1.607770 | Free band, infinite lattice |
| 2 | 1 | −1.221 | −1.1763(2) | AFQMC |
| 2 | 7/8 | −1.316 | −1.2721(6) | DMET |
| 4 | 1 | −0.913 | −0.8603(2) | AFQMC |
| 4 | 7/8 | −1.103 | −1.026(1) | Constrained-path AFQMC |
| 8 | 1 | −0.565 | −0.5247(2) | AFQMC |
| 8 | 7/8 | −0.867 | −0.766(1) | Constrained-path AFQMC |
| 12 | 1 | — | −0.3693(2) | AFQMC |
| 12 | 7/8 | — | −0.6438(19) | DMRG, infinite length and width six |

The dashes indicate parameters absent from Han's Table 2. At fixed density the positive double-occupancy operator makes the ground energy nondecreasing in \(U\). Thus a valid \(U=8\) lower bound also applies at \(U=12\). This inference does not supply independently optimized \(U=12\) literature values or certify the rounding of Han's output.

The free energies come from the thermodynamic row of C. L. Cortes et al., [*Multi-Texture Hamiltonian Quantum Simulation*, Table 17](https://arxiv.org/pdf/2612.19634v1#page=65). They serve as kinetic lower bounds for \(U\ge0\) before numerical rounding. The half-filled value is exactly \(-16/\pi^2\), by integrating the dispersion \(-2(\cos k_x+\cos k_y)\) over \(|k_x|+|k_y|\le\pi\) with measure \(2\,d^2 k/(2\pi)^2\). At \(U=8\), Table 17 also reports the following direct comparisons. The Anderson entries there are attributed to R. Valentí, J. Stolze and P. J. Hirschfeld, [*Phys. Rev. B* **43**, 13743(R) (1991)](https://doi.org/10.1103/PhysRevB.43.13743), whose abstract describes the grand-canonical construction. The numerical entries below come from Cortes et al.

| \(U=8\) lower-bound construction | \(n=1\) | \(n=7/8\) |
|:---|---:|---:|
| Uniform \(2\times2\) SOS | −1.051374 | −1.551374 |
| Five-site star | −0.828427 | −1.328427 |
| Uniform \(3\times3\) Anderson, canonical | −0.796690 | −1.031007 |
| Four-plaquette \(3\times3\) Anderson, grand canonical | −0.725695 | −0.972189 |
| Nonuniform \(3\times3\) SOS, separately optimized | −0.678731 | −0.966536 |

The exact star result at half filling is \(2-2\sqrt2\) [Cortes et al., Eq. (40) and Table 19](https://arxiv.org/pdf/2612.19634v1#page=66). At \(7/8\), reusing the nonuniform half-filled kernel gives −1.178731. The substantial gain from reoptimization illustrates the importance of the chemical potential and of how onsite weights are distributed.

The interacting reference column through \(U=8\) and at \(U=12,n=1\) uses J. P. F. LeBlanc et al., [*Phys. Rev. X* **5**, 041041 (2015), Tables II and V](https://arxiv.org/pdf/1505.02290#page=23). Their half-filled DMRG values at \(U=2,4,8,12\) are −1.176(1), −0.8605(5), −0.5241(1) and −0.3689(1). At \(U=8,n=7/8\) they give DMRG −0.759(4) and caution against interpreting their DMET extrapolation at this point. A later comparison by B.-X. Zheng et al., [*Science* **358**, 1155–1160 (2017), Fig. 1 and preceding text](https://arxiv.org/pdf/1701.00054#page=7), places the four methods within −0.767 ± 0.004. Off half filling, the constrained path can introduce systematic bias.

At \(U=12,n=7/8\), the [same paper's Fig. 6B](https://arxiv.org/pdf/1701.00054#page=17) gives relative stripe energies. For absolute values see B.-X. Zheng, [*Density Matrix Embedding Theory and Strongly Correlated Lattice Systems*, Table 5.4, p. 126](https://arxiv.org/pdf/1803.10259#page=147). The wavelength-eight stripe gives the DMRG value above and −0.6458(6) by twist-averaged AFQMC on \(16\times8\). These are finite-width comparisons. A further finite-system check is −0.6255 by variational Monte Carlo for wavelength six on \(48\times6\) [V. Marino, F. Becca and L. F. Tocchio, *SciPost Phys.* **12**, 180 (2022), Table 2, \(t'=0\)](https://doi.org/10.21468/SciPostPhys.12.6.180). All simulation values are estimates with method-specific uncertainties.

Two scope distinctions matter. [Anderson et al., arXiv:1207.4847, p. 10](https://arxiv.org/pdf/1207.4847#page=10) test the two-particle RDM approximation on a periodic \(4\times4\) lattice. [Barthel and Hübener, arXiv:1106.4966, Fig. 3 and Eq. (14)](https://arxiv.org/pdf/1106.4966#page=4) treat a spinless \(t\)–\(V\) model. Neither numerical experiment gives an infinite-lattice lower bound for the spinful onsite model in the table.

**Retrieval log.** All times are UTC on 2026-12-29. Han and Cortes Table 17 were retrieved at 21:34:50, LeBlanc Tables V and II at 21:34:50 and 21:34:57, Zheng et al. at 21:35:14–21:35:18, [Marino et al., full text](https://iris.polito.it/retrieve/handle/11583/2970183/65f020d0-cab4-44d2-80c7-0b7500e53802/SciPostPhys_12_6_180.pdf#page=10) at 21:35:18, Cortes Eq. (40) and Table 19 at 21:35:27, Zheng Table 5.4 at 21:35:50, the Valentí et al. abstract at 21:36:23, and Anderson et al. and Barthel–Hübener at 21:36:30.
