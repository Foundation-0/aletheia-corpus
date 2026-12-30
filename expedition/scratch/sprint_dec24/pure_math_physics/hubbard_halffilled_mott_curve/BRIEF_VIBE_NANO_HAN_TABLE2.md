# Literature Benchmark & Prior-Art Check: Infinite 2D Half-Filled Square-Lattice Hubbard Model ($n = 1, t' = 0$)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve`
Target output: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/LITERATURE_BENCHMARKS.md` (<= 40 lines, crisp, exact numbers with source citations).

## Tasks (Read-Only Fetch, Fast)
1. Fetch `https://arxiv.org/html/2006.06002v2` (or `https://arxiv.org/src/2006.06002` / `https://arxiv.org/abs/2006.06002` — Xizhi Han, *Quantum Many-body Bootstrap*, 2020) and extract **every** row of Table 2 (and any other 2D Hubbard table) for half filling ($n = 1, t' = 0$) across all $U$ values ($U = 2, 4, 6, 8, 12$, etc.), recording exact convention (standard $h_{\text{std}}$ vs particle-hole $h_{\text{PH}}$), truncation parameter $K$, and reported AFQMC/reference values.
2. Check if any 2021–2026 papers report tighter rigorous lower bounds (many-body bootstrap / SDP / RDMs / SOS / tensor-network lower bounds) on the infinite 2D square-lattice half-filled Hubbard model ($n = 1, t' = 0$) for $U \in \{2, 4, 6, 8, 12\}$ — e.g., Kull et al., Wang et al., Fawzi et al., Cho et al., Gao et al., Mazziotti et al. Note exact bounds and whether they are numerical floating-point SDP or exact rational / formally verified.
3. Also record published AFQMC / DMRG / exact-benchmark ground-state energy per site $e_0(U)$ and double occupancy $D(U) = \langle n_{i\uparrow} n_{i\downarrow} \rangle$ for 2D half-filled Hubbard at $U \in \{2, 4, 6, 8, 12\}$ from LeBlanc et al. (PRX 5, 041041, 2015, `arXiv:1505.02290`) or Qin et al. (`arXiv:1605.05435`).
4. Write `LITERATURE_BENCHMARKS.md` (<= 40 lines) with exact numbers, conventions, and URLs. Do NOT fabricate any figure — mark anything unavailable as `UNVERIFIED`.
