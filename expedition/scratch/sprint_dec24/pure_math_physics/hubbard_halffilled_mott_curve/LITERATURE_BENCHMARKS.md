# Literature Benchmarks: Infinite 2D Half-Filled Square-Lattice Hubbard Model (n=1, t'=0)

Convention throughout: standard Hamiltonian H = -t Σ_<xy>,σ c†_xσ c_yσ + U Σ_x n_x↑ n_x↓, t=1, ordered NN pairs, unit lattice spacing (Han eq. 5). NOT particle-hole shifted. Energies per site in units of t.

## 1. Han, "Quantum Many-body Bootstrap", arXiv:2006.06002v2 (https://arxiv.org/html/2006.06002v2)
Table 2, n=1 (2D square lattice, thermodynamic limit). K = locality cutoff of bootstrap constraint operators; K=7 values are rigorous SDP lower bounds; K=∞ values are extrapolations from 4≤K≤7 (floating-point SDP, NOT exact rational/formally verified).

| U | E_lb (K=7) | E_lb (K=∞) | E_AFQMC | E_DMET | E_DMRG |
|---|-----------|-----------|---------|--------|--------|
| 2 | -1.221 | – | -1.1763(2) | -1.1764(3) | -1.176(1) |
| 4 | -0.913 | – | -0.8603(2) | -0.8604(3) | -0.8605(5) |
| 6 | -0.705 | -0.66(2) | -0.6568(3) | -0.6562(5) | -0.6565(1) |
| 8 | -0.565 | -0.54(2) | -0.5247(2) | -0.5234(10) | -0.5241(1) |
| 12 | UNVERIFIED (not in Table 2) | | | | |

Table 3 (n=1) double-occupancy bounds D: d_lb(K=7) = 0.160/0.106/0.071/0.049 and d_lb(K=∞) = 0.161(6)/0.108(7)/0.072(5)/0.050(3) for U=2/4/6/8; d_ub(K=7) = 0.224/0.169/0.117/0.079. AFQMC is numerically exact at half filling (no sign problem). AFQMC/DMET/DMRG values above are quoted from LeBlanc et al. (ref [5]).

## 2. Tighter rigorous lower bounds, 2021–2026 (checked)
- No paper found reporting tighter rigorous lower bounds on e0 of the infinite 2D half-filled Hubbard model for U in {2,4,6,8,12} beyond Han 2020. Han's K=7 / K=∞ bounds remain the only published infinite-lattice bootstrap energy bounds found.
- Wang, Surace et al., "Certifying ground-state properties…", arXiv:2310.05844 — SDP bounds but Heisenberg models only (no 2D Hubbard).
- "Bootstrapping Quantum Hamiltonians with Symmetry" (Hamiltonian Bootstrap), arXiv:2410.00810 — demonstrates 1D Hubbard only (L=10, 100); no 2D half-filled results.
- Grover, "Rigorous lower bound on the Mott gap in the Hubbard model on arbitrary graphs", arXiv:2612.19847 (2026) — bounds the Mott/charge gap, a different quantity than e0; no e0(D) table found.
- Kull / Fawzi / Cho / Gao / Mazziotti: no 2021–2026 infinite-2D-half-filled-Hubbard e0 lower bounds found. All bootstrap/SDP bounds above are numerical floating-point, none exact-rational or formally verified.

## 3. AFQMC benchmarks, LeBlanc et al., PRX 5, 041041 (2015), arXiv:1505.02290 (https://arxiv.org/html/1505.02290)
Tables 2 & 3, n=1, T=0, thermodynamic limit. AFQMC row (numerically exact at n=1):

| U | e0 (AFQMC) | D (AFQMC) |
|---|-----------|-----------|
| 2 | -1.1763(2) | 0.1923(3) |
| 4 | -0.8603(2) | 0.1262(2) |
| 6 | -0.6568(3) | 0.0810(1) |
| 8 | -0.5247(2) | 0.0540(1) |
| 12 | -0.3693(2) | 0.0278(1) |

(DMET/DMRG cross-checks in same tables agree within errors, e.g. U=12: DMET -0.3685(10), DMRG -0.3689(1); D: 0.02780(3), 0.0278(1).)

## UNVERIFIED
- Qin et al. arXiv:1605.05435: that ID resolves to an unrelated paper ("Upper bound for the average entropy production…"); correct Qin AFQMC reference UNVERIFIED.
- Any U=12 bootstrap bound (Han Table 2 stops at U=8): UNVERIFIED.
