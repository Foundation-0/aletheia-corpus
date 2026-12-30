# Prior art for the two spin systems

**Live search on 30 December 2026.** All comparisons below use a single copy of each undirected bond, spin operators \(S=\sigma/2\), and energy per site. A coefficient of one on \(\sigma_i\cdot\sigma_j\) would multiply the energy by four. For SS, \(g=J_{\rm square}/J_{\rm dimer}\) and the dimer coefficient is one. For the triangular lattice, \(q=J_2/J_1\) and \(J_1=1\). There are two square bonds and half a dimer per SS site, and three bonds of **each** shell per triangular site. In the NN-only triangular problem a per-bond energy must therefore be multiplied by three.

## Coverage and level of evidence

I searched by both lattice names and by combinations of *ground-state energy*, *critical frustration*, *dimer*, *plaquette*, *lower bound*, *cluster RDM*, *semidefinite*, *LTI*, *Anderson*, *rational* and *certificate*. I checked arXiv text and literature search, APS PRX and PRB records, SciPost, preprint indexes, Zenodo and public repository submissions. Direct Zenodo pages were intermittently rate-limited. I retrieved the five requested records by DOI from [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25643657) and searched DOI titles and descriptions, including the Zenodo prefix, for both lattices. This caught recent records missing from general web results. Version links below identify the records used. Repository results are public proposals, subject to correction.

I read the papers or the portions identified below where available. Zenodo results are from deposit descriptions unless a paper is identified. I did not rerun other authors' certificates. An author-reported exact or interval proof, a solver number, an analytical formula, a phase boundary and an energy estimate have different meanings. I use even plausible stronger pending claims to limit priority statements. Failure to find a paper cannot establish an absolute record.

## Shastry–Sutherland

A lower endpoint \(a\) for the dimer phase gives \(e(g)=-3/8\) for \(0\le g\le a\). An upper endpoint \(b\) comes from a state competing with the dimers and supplies no energy lower bound at \(b\). This distinction matters for every target beyond \(1/2\).

| Source | Scope, normalization and result |
|---|---|
| [Shastry and Sutherland, Physica B+C 108 (1981)](https://doi.org/10.1016/0378-4363(81)90838-X), [author copy](https://physics-legacy.pbsci.ucsc.edu/~sriram/papers/paper_19.pdf) | Isotropic spin-half specialization, square exchange as scale, diagonal ratio \(1/g\). Triangle decomposition gives exact \(-3/8\) per site in dimer units through \(g=1/2\), compatible periodic volumes and TL. |
| [Löw and Müller-Hartmann](https://doi.org/10.1023/A:1013871430856), [cond-mat/0104385](https://arxiv.org/abs/cond-mat/0104385), §§II–III | Their diagonal \(J_1\), square \(J_2\), \(g=J_2/J_1\). Finite-cluster diagonalization used for a bulk statement. Reported spin-half \(0.5914\le g_d\le0.7050\), including a 31-site lower test. Numerical thresholds. |
| [Zenodo 24807564](https://doi.org/10.5281/zenodo.24807564) | Dimer \(J\), edge \(J'\), so their \(J'/J=g\). Exact 14- and 16-spin decompositions. \(-3/8\) through \(3/5\) for even \(L\ge10\), through \(1217/2000\) for even \(L\ge12\), also TL. |
| [Zenodo 25769247](https://doi.org/10.5281/zenodo.25769247) | Dimer one. Reported exact integer 18-site proof and separate small-torus check. \(-3/8\) through \(30/47\) for even \(L\ge4\) and TL. |
| [Zenodo 25643697](https://doi.org/10.5281/zenodo.25643697) | Dimer one, TL trial circuit. Upper energy at \(697/1000\) enclosed in \([-0.375018470703,-0.375018470702]\). Establishes a phase upper endpoint. |
| [Ghergich, revision 2, pp. 1–9](https://hexagonmath.org/pdf/2612.12046v1), [parallel listing](https://aixiv.online/abs/2612.12948) | Dimer one, TL. Two overlapping nine-dimer patches. Reports \(0.657072465\le g_d\le0.677630\) **under stated numerical assumptions**. The upper trial state beats \(-3/8\) by over \(0.00000049206429\) at the right endpoint. Retained as a conservative comparison. |
| [Corboz and Mila, PRB 87, 115144](https://doi.org/10.1103/PhysRevB.87.115144) | Infinite tensor-network estimate \(g_d\simeq0.675(2)\). An estimate of a transition does not certify the dimer energy at \(27/40\). |
| [Wessel et al., PRB 98, 174432](https://doi.org/10.1103/PhysRevB.98.174432), [1808.02043](https://arxiv.org/abs/1808.02043) | \(J/J_D=g\). Dimer-basis QMC thermodynamics includes \(g=0.5,0.55,0.6\). The energy per dimer in Fig. 3 pertains to an auxiliary sign-modified Hamiltonian. Its weak-coupling \(-3/4\) is \(-3/8\) per spin. No target-window energy lower number taken from that plot. |
| [2501.00096, Table V](https://arxiv.org/abs/2501.00096) | \(J_s/J_d=g\), per spin in \(J_d\). At \(0.8\), \(6\times6\) ED \(-0.4517531\), combined variational zero-variance TL estimate \(-0.4481(3)\), cylinder DMRG extrapolation \(-0.44837(30)\). |
| [2609.22907](https://arxiv.org/abs/2609.22907) | \(J_1/J_2=g\), extrapolated magnetic phase boundary near \(0.78\). A lower boundary for Néel order is a different observable. |

### SS comparison obtained by adding Hamiltonians

Write \(D\) for the physical dimer sum and \(X\) for the NN square sum. The posted unit-square-exchange TL lower bound is \(-0.6735290\) per spin in [proposal 411108](https://github.com/lefttosolve2/open-math-agents/pull/411108), following [406080](https://github.com/lefttosolve2/open-math-agents/pull/406080) at \(-0.6735306\). From \(D+gX=(D+aX)+(g-a)X\) for \(g\ge a\), the two independent results imply

\[
 B_a(g)=-3/8-(673529/10^6)\max(0,g-a).
\]

This is interpolation in **two exchange coefficients**, including the pure square endpoint. It is not extrapolation of a concave energy function past two finite \(g\) values. Column 2 uses the strongest conditional preprint. Column 3 uses [proposal 413019](https://github.com/lefttosolve2/open-math-agents/pull/413019), a second benchmark. These lines are derived here, with the evidentiary status of their inputs. Neither enters our exact proof.

| \(g\) | \(a=0.657072465\) | \(a=0.655062\) | Our exact lower | Tag |
|---:|---:|---:|---:|:---:|
| 0.5 | −0.375 | −0.375 | −0.375 | N0 |
| 0.675 | −0.387074715 | −0.388428821 | −0.3987845 | N0 |
| 0.70 | −0.403912940 | −0.405267046 | −0.4117097 | N0 |
| 0.75 | −0.437589390 | −0.438943496 | −0.4403443 | N0 |
| 0.78 | −0.457795260 | −0.459149366 | −0.4583348 | N0 |
| 0.80 | −0.471265840 | −0.472619946 | −0.4712026 | N1 |
| 0.85 | −0.504942290 | −0.506296396 | −0.5035684 | N1 |
| 1 | −0.605971640 | −0.607325746 | −0.6048534 | N1 |

Comparators are displayed rounded. At 0.78 the conditional result changes the classification, so the conservative tag is used. At 0.80 the improvement over the stronger line is only about \(0.00006324\). N1 means the first **direct** exact-rational energy certificate located at that point, with weaker implied bounds as shown. I found no previously tabulated lower energies for these three points that would justify calling them direct numerical improvements over a published table.

## Triangular lattice

| Source | Scope and result in the triangular convention |
|---|---|
| [Anderson, Phys. Rev. 83, 1260](https://doi.org/10.1103/PhysRev.83.1260) | General cluster principle. Applying it to triangles in both shells gives \(-3(1+q)/4\) per spin. Each NNN sublattice is itself triangular. |
| [Majumdar and Shastry (1976)](https://doi.org/10.1080/14786437608221128), [author copy](https://physics-legacy.pbsci.ucsc.edu/~sriram/papers/paper_4.pdf) | Seven-site centered hexagon, isotropic \(q=0\) specialization. The older rounded anisotropy formula gives approximately \(-0.687\). Su quotes \(-0.68634\) for the fixed 2:1 weighting. Older scan checked by indexed excerpt and secondary quotation, excluded from fine comparisons. |
| [Zenodo 25526038](https://doi.org/10.5281/zenodo.25526038) | \(q=0\), TL, exact wheel \((2\sqrt5-7)/4\). The record's separate Hubbard and kagome numbers concern other Hamiltonians. |
| [Zenodo 25563872](https://doi.org/10.5281/zenodo.25563872), [paper, Table 1](https://hexagonmath.org/pdf/2612.06697v1), [Zenodo 25774407](https://doi.org/10.5281/zenodo.25774407) | NN triangular TL. Table 1 gives the isotropic physical Anderson lower bound \(-0.6342\) per site. \(+0.1158J\) is the sign-problem **cost** per spin at zero temperature. The \(J_1\)–\(J_2\) extension is square. The SS discussion concerns basis rotations. |
| [Zenodo 25643657](https://doi.org/10.5281/zenodo.25643657) | \(q=0\), \(L\ge5\) periodic and TL, 13-site cluster-RDM dual. Reported \([-0.5967,-3/8]\) per site. The description also cites elementary numerical 21-site triangle and 19-site hexagon bounds \(-0.64135,-0.67364\). |
| [Zenodo 25027064](https://doi.org/10.5281/zenodo.25027064), [code](https://github.com/ronak14p/triangular-lattice-heisenberg-ground-state-energy) | \(q=0\), TL, 18-site patch and strip trial state. Strict \(-584281/10^6<e<-5350541/10^7\), per bond divide by three. The additional 24-site quotient ceiling below \(-563/1000\) limits a particular proof family. |
| [Su, Zenodo 25750641](https://doi.org/10.5281/zenodo.25750641), [earlier record](https://doi.org/10.5281/zenodo.25445809), [paper, Thm. 5](https://aixiv.online/pdf/2612.07486) | Exact analytical curve, \(J_1=1,J_3=0\), every \(q\ge0\), periodic \(L\ge4\) and TL. The explicit values below are the relevant prior, including nonzero frustration. The identifier 2612.07486 here belongs to aiXiv. |
| [Zhu and White, PRB 92, 041105](https://doi.org/10.1103/PhysRevB.92.041105), [Hu et al., PRB 92, 140403](https://doi.org/10.1103/PhysRevB.92.140403) | Cylinder studies, unit \(J_1\). Su quotes cylinder energies from about \(-0.5104\) to \(-0.5145\) at \(q=1/8\) for the latter. |
| [Iqbal et al., PRB 93, 144411](https://doi.org/10.1103/PhysRevB.93.144411), [1601.06018](https://arxiv.org/abs/1601.06018) | Tables for \(q=0,1/8\), energies per spin. At zero, TL DMRG \(-0.551(2)\) and a quoted Green-function Monte Carlo estimate \(-0.5458(1)\). At \(1/8\), TL VMC with variance extrapolation \(-0.51235(20)\), DMRG \(-0.5126(5)\), \(6\times6\) torus ED \(-0.515564\). |
| [Viteritti et al., 2602.02665](https://arxiv.org/abs/2602.02665) | NN \(q=0\), per site, TL extrapolation \(-0.55168(2)\). |

### Exact curve and interpolation

For \(x=q,\ x_a=(9-2\sqrt6)/57\), Su's curve on this grid is

\[
 b(x)=\begin{cases}
 -3/4+(11x-2+\sqrt{121x^2-50x+5})/2+3x/4,&0\le x\le x_a,\\
 -3(1+5x+\sqrt{61x^2-30x+5})/16,&x_a\le x\le 1/5.
 \end{cases}
\]
In particular \(b(1/8)=-(39+3\sqrt{141})/128\) and \(b(1/5)=-3/5\). The radical values admit rational lower roundings by squaring integers.

The infimum of affine trial energies is concave. The chord from the posted \(A=-0.568440\) at zero to \(b(1/5)\) already improves the analytical number at \(0.06\). One can do better by joining \(A\) to a tangent point \(t\) on the second branch. Solve \(b(t)-tb'(t)=A\), equivalently
\((5-15t)/\sqrt{61t^2-30t+5}=-16A/3-1\).
The left side decreases there, giving \(t\simeq0.1451088933\). Use \(A+x(b(t)-A)/t\) up to \(t\) and \(b(x)\) thereafter. The second branch is concave, and the first branch lies below this line on its range. This comparison uses a public proposal for the anchor. Even the baseline at zero depends on which entries one counts.

| \(q\) | Su, rounded | With interpolation, rounded | Our exact lower | Tag |
|---:|---:|---:|---:|:---:|
| 0 | −0.631966011 | −0.568440000 | −0.5862295 | N0 |
| 0.06 | −0.594679553 | −0.574916330 | −0.5623426 | N2 |
| 0.10 | −0.584165520 | −0.579233883 | −0.5517897 | N2 |
| 0.125 | −0.582992393 | −0.581932353 | −0.5474462 | N2 |
| 0.15 | −0.584698728 | −0.584698728 | −0.5441961 | N2 |
| 0.20 | −0.600000000 | −0.600000000 | −0.5435389 | N2 |

To check all strict comparisons without rounding, the interpolation slope is negative and \(b(x)\) on the second branch is at most \(-(51+9\sqrt5)/122<-0.58\). Hence the entire comparison is at most \(A\), already strictly below all five new positive-\(q\) endpoints.

A related local, unpublished 14-site NN calculation reports −0.58359 per site at zero. That geometry informed the present search. The public comparison at zero is stronger.

## Checks on nearby methods and finite tori

* [Kull, Schuch, Dive and Navascués, PRX 14, 021008](https://doi.org/10.1103/PhysRevX.14.021008), [2212.03014](https://arxiv.org/abs/2212.03014). Thermodynamic LTI and renormalization, Heisenberg exchange \(\sigma\cdot\sigma/4\). Their triangular **regions** in 2D belong to a square lattice. Their frustrated \(J_1\)–\(J_2\) example is a chain. I found no SS or triangular Bravais energy number.
* [Wang et al., PRX 14, 031006](https://doi.org/10.1103/PhysRevX.14.031006), [2310.05844](https://arxiv.org/abs/2310.05844), and [Wang et al., SciPost Phys. 21, 074](https://doi.org/10.21468/SciPostPhys.21.3.074), [2604.01555](https://arxiv.org/abs/2604.01555). Finite periodic chain and square calculations using Pauli matrices with spin normalization. As a cross-check, the latter's Table 12 gives \(-0.514628\) and \(-0.510813\) for the two SDP treatments of the square \(10\times10\), \(J_1=1,J_2=1/2\), per spin. Both square diagonals occur. These numbers are inapplicable to both targets.
* [Tarrach and Valentí, PRB 41, 9611](https://doi.org/10.1103/PhysRevB.41.9611) is square-lattice cluster work. [Kránitz and Penc, 2601.07800](https://arxiv.org/abs/2601.07800) treats pyrochlore. [Zenodo 24618645](https://doi.org/10.5281/zenodo.24618645) gives an integer/rational pyrochlore example with counterterms. These are methodological precedents. I found no additional target-specific finite-torus SDP number in these searches.
* [Proposal 224200](https://github.com/lefttosolve2/open-math-agents/pull/224200) gives a triangular \(q=0\) numerical \(4\times5\) torus value \(-11.162129060/20\), then claims a plane lower bound \(-0.5581065\). The posted counting argument fails. For instance the torus edge from \((3,0)\) to \((0,0)\) has plane separation three. Translating it does not generate unit displacements. A small eigenvector residual alone also cannot exclude a lower eigenvalue. I excluded this proposed transfer. Its separate open-product upper estimate is \(-0.4868649\).

## Additional public comparison records

All links below are proposal pages. I list the numbers as claimed in the summaries, without treating repository status as independent validation. The SS convention is \(g\) with dimer exchange one and a TL dimer energy of \(-3/8\) up to the left endpoint. For compactness, a single number after “lower” or “upper” is a bound on \(g_d\). In the triangular rows the variable is the **TL energy per site** at \(q=0\).

| SS quantity | Reported values by source |
|---|---|
| Lower | [228728](https://github.com/lefttosolve2/open-math-agents/pull/228728) 127/200, [232306](https://github.com/lefttosolve2/open-math-agents/pull/232306) 0.640, [240507](https://github.com/lefttosolve2/open-math-agents/pull/240507) 0.650, [310235](https://github.com/lefttosolve2/open-math-agents/pull/310235) 259/400, [324850](https://github.com/lefttosolve2/open-math-agents/pull/324850) 0.65227935, [405940](https://github.com/lefttosolve2/open-math-agents/pull/405940) 32753/50000, [413019](https://github.com/lefttosolve2/open-math-agents/pull/413019) 327531/500000 |
| Interval | [250607](https://github.com/lefttosolve2/open-math-agents/pull/250607) [66561/102400, 68543/100000], [258009](https://github.com/lefttosolve2/open-math-agents/pull/258009) [16287/25000, 68347/100000], [278318](https://github.com/lefttosolve2/open-math-agents/pull/278318) [0.652235, 0.680517], [287699](https://github.com/lefttosolve2/open-math-agents/pull/287699) [0.6522703, 0.680394], [296541](https://github.com/lefttosolve2/open-math-agents/pull/296541) [0.65227910, 0.67998961], [394412](https://github.com/lefttosolve2/open-math-agents/pull/394412) [0.635, 0.69246] |
| Upper | [226376](https://github.com/lefttosolve2/open-math-agents/pull/226376) 0.6933, [228826](https://github.com/lefttosolve2/open-math-agents/pull/228826) 0.6921, [229151](https://github.com/lefttosolve2/open-math-agents/pull/229151) 0.691, [241998](https://github.com/lefttosolve2/open-math-agents/pull/241998) 0.6908, [242079](https://github.com/lefttosolve2/open-math-agents/pull/242079) 0.686, [245869](https://github.com/lefttosolve2/open-math-agents/pull/245869) 0.6855, [276986](https://github.com/lefttosolve2/open-math-agents/pull/276986) 0.704, [294613](https://github.com/lefttosolve2/open-math-agents/pull/294613) 0.680143002, [360576](https://github.com/lefttosolve2/open-math-agents/pull/360576) 0.6793, [370640](https://github.com/lefttosolve2/open-math-agents/pull/370640) 0.697, [383949](https://github.com/lefttosolve2/open-math-agents/pull/383949) 0.67918, [402548](https://github.com/lefttosolve2/open-math-agents/pull/402548) 0.6785, [412243](https://github.com/lefttosolve2/open-math-agents/pull/412243) 0.678496 |

| Triangular quantity | Reported values by source |
|---|---|
| Interval | [277028](https://github.com/lefttosolve2/open-math-agents/pull/277028) [−0.5727126, −0.5436611], [287588](https://github.com/lefttosolve2/open-math-agents/pull/287588) [−0.572393459, −0.544187492], [296385](https://github.com/lefttosolve2/open-math-agents/pull/296385) [−0.5723905, −0.54486669], [300428](https://github.com/lefttosolve2/open-math-agents/pull/300428) [−0.5714015, −0.54486669], [318511](https://github.com/lefttosolve2/open-math-agents/pull/318511) [−0.57140076, −0.54488840], [334943](https://github.com/lefttosolve2/open-math-agents/pull/334943) [−0.5713995412, −0.5448947414], [353517](https://github.com/lefttosolve2/open-math-agents/pull/353517) [−0.568454, −0.5468], [380058](https://github.com/lefttosolve2/open-math-agents/pull/380058) [−0.568445, −0.546894], [382472](https://github.com/lefttosolve2/open-math-agents/pull/382472) [−0.568440, −0.546905] |
| Lower | [225213](https://github.com/lefttosolve2/open-math-agents/pull/225213) −0.59491, [225244](https://github.com/lefttosolve2/open-math-agents/pull/225244) −0.595500, [232128](https://github.com/lefttosolve2/open-math-agents/pull/232128) −0.5965, [241768](https://github.com/lefttosolve2/open-math-agents/pull/241768) −4181805646009/6000000000000, [276741](https://github.com/lefttosolve2/open-math-agents/pull/276741) −0.595, [277564](https://github.com/lefttosolve2/open-math-agents/pull/277564) −0.5965, [322660](https://github.com/lefttosolve2/open-math-agents/pull/322660) −0.5961, [346506](https://github.com/lefttosolve2/open-math-agents/pull/346506) −0.5860, [346828](https://github.com/lefttosolve2/open-math-agents/pull/346828) −471195296909/824633720832, [347858](https://github.com/lefttosolve2/open-math-agents/pull/347858) −0.578581, [370659](https://github.com/lefttosolve2/open-math-agents/pull/370659) −0.5967, [380098](https://github.com/lefttosolve2/open-math-agents/pull/380098) −0.59495, [402886](https://github.com/lefttosolve2/open-math-agents/pull/402886) −0.594, [408042](https://github.com/lefttosolve2/open-math-agents/pull/408042) −0.5925 |
| Upper | [225350](https://github.com/lefttosolve2/open-math-agents/pull/225350) −0.54069, [246659](https://github.com/lefttosolve2/open-math-agents/pull/246659) −0.5419, [295131](https://github.com/lefttosolve2/open-math-agents/pull/295131) −0.53037, [401796](https://github.com/lefttosolve2/open-math-agents/pull/401796) −0.54702, [411956](https://github.com/lefttosolve2/open-math-agents/pull/411956) −0.547040 |

The [SS trial state at 0.6785](https://github.com/lefttosolve2/open-math-agents/pull/402548) has claimed energy at most −1500010684405341821/4000000000000000000. Additional listings with no standalone comparable numerical endpoint established from the summaries include [345672](https://github.com/lefttosolve2/open-math-agents/pull/345672), [345050](https://github.com/lefttosolve2/open-math-agents/pull/345050), [321080](https://github.com/lefttosolve2/open-math-agents/pull/321080), [301450](https://github.com/lefttosolve2/open-math-agents/pull/301450), [295132](https://github.com/lefttosolve2/open-math-agents/pull/295132), [292544](https://github.com/lefttosolve2/open-math-agents/pull/292544), [251402](https://github.com/lefttosolve2/open-math-agents/pull/251402), [244030](https://github.com/lefttosolve2/open-math-agents/pull/244030), [345518](https://github.com/lefttosolve2/open-math-agents/pull/345518), [333514](https://github.com/lefttosolve2/open-math-agents/pull/333514), [294669](https://github.com/lefttosolve2/open-math-agents/pull/294669), [284165](https://github.com/lefttosolve2/open-math-agents/pull/284165), [277496](https://github.com/lefttosolve2/open-math-agents/pull/277496), [252269](https://github.com/lefttosolve2/open-math-agents/pull/252269), [251411](https://github.com/lefttosolve2/open-math-agents/pull/251411), [250720](https://github.com/lefttosolve2/open-math-agents/pull/250720), [226136](https://github.com/lefttosolve2/open-math-agents/pull/226136).

