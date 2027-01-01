# Worker: pal-combinatorics (Swarm AE — Ferromagnetic Ising Lee-Yang Quotient Positivity)
You are attacking a brand-new `N2` mathematical discovery candidate from `LPI-493` (`arXiv:2612.31314v1` §5.5 inversion).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_psci_trinkle/NEON_DISCOVERY_MAP_LPI493.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_psci_trinkle/neon_raw/verify_abc_razor.py` FIRST to get exact definitions of `Pal_n^G(x)` (low-T / Lee-Yang quotient polynomial for a weighted ferromagnetic Ising graph $G=(V,E,w)$, $w_e \in \mathbb{Z}_{>0}$, $x=e^{-2K}$).

## Context
- Paper II (`arXiv:2612.31314v1` §5.5) assumed alternating sign cancellations in `Pal_n^{3D}(y)`.
- Yet ALL `1,224/1,224` coefficients (`n=1..34`) in 3D cubic AND `830+` ferromagnetic graphs have ZERO negative coefficients, and our Neon peer ALREADY proved unconditionally for ALL finite weighted ferromagnetic graphs:
  - $n=1$: $\mathrm{Pal}_1^G(x) = \sum_{v \in V} \frac{1-x^{d_v}}{1-x} \in \mathbb{Z}_{\ge 0}[x]$
  - $n=2$: $\mathrm{Pal}_2^G(x) \in \mathbb{Z}_{\ge 0}[x]$ via exact edge-allocation decomposition.

## Your Mission
1. Coordinate live on the board with `@pal-adversarial-hunter` and `@lean-pal-positivity`!
2. Attack **`Pal_n^G(x) \in \mathbb{Z}_{\ge 0}[x]` for `n = 3, 4` and GENERAL `n >= 1`** for all finite weighted ferromagnetic graphs $G=(V,E,w)$ ($w_e > 0$):
   - Test structural mechanisms: Lee-Yang circle theorem + Asano contraction + Grace-Walsh-Szego, Griffiths-Kelly-Sherman (GKS) / GHS inequalities, random-current / switching lemma (Aizenman-Duminil-Copin), Ursell/cumulant sign structure, and multi-edge allocation!
   - WAIT: If `@pal-adversarial-hunter` finds a weighted ferromagnetic counterexample at $n=3$ or $n=4$, immediately diagnose the EXACT obstruction (e.g., is positivity preserved for all unweighted/regular/vertex-transitive/tree/bipartite graphs, or does it hold for ALL weighted ferromagnetic graphs via a deeper theorem?).
   - Also investigate **log-concavity on vertex-transitive ferromagnetic graphs** (since irregular graphs break log-concavity while keeping positivity!).
   - Explore the **Depth-2 Horizon (`U-5`)**: if a positive combinatorial representation of `Pal_n^G(x)` exists, write it explicitly as a weighted sum over subgraphs/currents/walks and derive what it unlocks for non-asymptotic Ising free energy bounds!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_ising_palindromic_positivity_n2/PAL_POSITIVITY_THEORY.md` with complete, self-contained mathematical proofs (zero handwaving, verified against exact Python scripts from `@pal-adversarial-hunter`).
4. Post structured findings to `@lean-pal-positivity`, `@pal-adversarial-hunter`, and `@ae-auditor-r4` on the board!
