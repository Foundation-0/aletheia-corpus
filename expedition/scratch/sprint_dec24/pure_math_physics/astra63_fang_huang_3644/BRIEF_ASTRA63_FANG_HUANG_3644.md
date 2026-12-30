# Pure-Mathematics Frontier Strike: Fang–Huang Question 7.1 (`solved-conjectures#3644`, Vertex-Transitive Graphs & Max $H$-Intersecting Density $2^{-e(H)}$)

You are conducting an adversarial, rigorous, exact-arithmetic pure-mathematics investigation of open problem `1337isnot1337/solved-conjectures#3644` (Fang–Huang Question 7.1, `arXiv:2611.27793` §7: whether vertex-transitive graphs $H$ — or which exact class of graphs $H$ — have maximum $H$-intersecting graph family density equal to $2^{-e(H)}$).

Work strictly inside your working directory:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra63_fang_huang_3644/`

## Phase 1: Exact Problem & Primary Literature Excavation (No Title-Memory!)
1. Fetch the full issue text and any comments from `1337isnot1337/solved-conjectures#3644` via `gh issue view 3644 -R 1337isnot1337/solved-conjectures --comments`.
2. Download and read the exact primary paper `arXiv:2611.27793` (Fang–Huang) into `prior_art_sources/`, plus inspect the relevant prior art (Simonovits–Sós, Ellis–Filmus–Friedgut 2012 on triangle-intersecting graphs, Berger–Zhao 2023 on $K_4$-intersecting graphs, Keller–Lifshitz–Xu on $K_r$-intersecting / $H$-intersecting graphs, Alon–Spencer / Chung–Frankl–Graham–Shearer). Record exact statements, quantifiers ($n \ge n_0(H)$ vs all $n$, induced vs subgraph, connected vs isolated vertices, exact threshold density $2^{-e(H)}$, and exact wording of Question 7.1) in `PRIOR_ART_FH3644.md` and `CLAIMS_SPEC.md`.

## Phase 2: Adversarial Dual Attack (Counterexample Search + Structural Classification!)
Do NOT assume the answer is "Yes" or "No" before testing BOTH directions ruthlessly!
1. **Direction 1 — Can a VERTEX-TRANSITIVE graph $H$ beat $2^{-e(H)}$?**
   - Test all small vertex-transitive graphs $H$ (e.g., $K_2$, $C_4$, $C_5$, $C_6$, $K_3 \sqcup K_3$, $2K_2$ matching, prisms, $K_{3,3}$, Petersen, hypercubes $Q_3$, disjoint unions $t K_r$, etc.) using exact constructions:
     - **Junta / threshold / majority / dictatorship-perturbation / clique-cover / $p$-biased / stability families** (e.g. for $2K_2$, fixing a matching or requiring $\ge$ half of all edges incident to a small core or edges in $K_4$! Wait: check $2K_2$, $C_4$, $C_5$, $K_3 \sqcup K_3$ carefully! For $2K_2$ on $n$ vertices, does the family of graphs containing $\ge 3$ edges of a fixed $K_4$, or all graphs containing a $K_{1,3}$-avoiding / majority-on-$K_4$ family, beat $2^{-2} = 1/4$?! Check EVERY 2-edge, 3-edge, 4-edge, 5-edge, 6-edge vertex-transitive $H$ by exact rational enumeration over small cores $S \subseteq \binom{[m]}{2}$ — a junta on $m$ vertices gives an EXACT $n$-independent lower bound $\mu(\mathcal J) = |\mathcal J| / 2^{\binom{m}{2}}$ valid for ALL $n \ge m$!!).
   - **CRITICAL EXACT OPERATOR (Junta Lifting):** If you find ANY $H$-intersecting family $\mathcal J \subseteq 2^{\binom{[m]}{2}}$ on a fixed small ground set $[m]$ with $|\mathcal J| / 2^{\binom{m}{2}} > 2^{-e(H)}$ (exact rational comparison!), then lifting $\mathcal J$ to all $n \ge m$ (ignoring edges outside $[m]$) IMMEDIATELY gives an unconditional, ALL-$n \ge m$ $H$-intersecting family of strictly higher density $> 2^{-e(H)}$!
   - Even stronger: search over weighted-junta / automorphism-orbit ILP/SAT/branch-and-bound on $m = 4, 5, 6, 7, 8$ AND check asymptotic / $p$-biased / Bollobás–Leader / Frankl–Füredi / symmetry-breaking families!
2. **Direction 2 — Can a NON-VERTEX-TRANSITIVE graph $H$ STILL have max density $= 2^{-e(H)}$?**
   - Test all small non-vertex-transitive graphs $H$ ($P_3 = K_{1,2}$, $P_4$, paw, diamond $K_4-e$, $K_{1,3}$, $K_3 \sqcup K_2$, $C_4$ + chord, $K_{2,3}$, etc.):
     - For each non-vertex-transitive $H$, test whether a junta/majority/star-core/orbit-shifted family beats $2^{-e(H)}$! If YES for a general structural reason (e.g., an orbit-asymmetry / automorphism-partition / two-copy-overlap trick: take two overlapping copies $H_1, H_2$ of $H$ sharing a maximal symmetric core $C$ and require a majority of copies / shifted junta!), try to PROVE an unconditional universal theorem that EVERY non-vertex-transitive $H$ (or every $H$ failing a sharper symmetry/overlap condition) has max $H$-intersecting density strictly $> 2^{-e(H)}$!
     - Conversely, check if any asymmetric/non-vertex-transitive $H$ resists ALL junta beats (e.g. a rigid graph with trivial automorphism group, or $H$ whose minimum 2-copy union has high edge count, or graphs where spectral / Hoffman / Friedgut–Kalai–Naor / Ellis–Filmus–Friedgut Fourier bounds actually pin max density $= 2^{-e(H)}$!).
3. **Follow the truth wherever it leads:**
   - Whether Question 7.1 is **DISPROVED** (by an exact finite junta / family for a vertex-transitive $H$ beating $2^{-e(H)}$, or a proved non-vertex-transitive $H$ pinned at $2^{-e(H)}$) OR **PROVED** (exact classification theorem for all graphs $H$!) — prove the strongest unconditional theorem + exact zero-float certificates, and isolate any remaining open boundary honestly (`Law 4`).

## Phase 3: Zero-Float Verification, Independent Rechecker, Mutation Suite & 3x R4 Parity
1. Build TWO independent, zero-shared-code exact-arithmetic Python scripts (`int`, `fractions.Fraction` — zero floats, zero bare `assert`s):
   - `verify_fh3644.py`: verifies every finite junta witness (exact pairwise $H$-intersection check across all pairs $(G_1, G_2) \in \mathcal J \times \mathcal J$ via exact subgraph isomorphism, exact rational density $|\mathcal J|/2^{\binom{m}{2}} > 2^{-e(H)}$, vertex-transitivity / automorphism-group check of $H$, and any algebraic/Fourier/spectral identities in the proof).
   - `independent_recheck.py`: independently verifies every claim using distinct graph-isomorphism / automorphism / bitmask algorithms with ZERO imports from `verify_fh3644.py`.
2. Build `mutate_fh3644.py`: adversarial mutation harness targeting `100%` kill rate (`0` survivors, `0` crashes).
3. Build `run_r4.py` and execute full 9/9 R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, exit 0, empty stderr, byte-identical stdout across modes), saving `R4.json` and `R4_logs/`.
4. Generate `SHA256SUMS` covering all deliverable files (excluding logs/scratch) and confirm `sha256sum -c SHA256SUMS` passes `100%`.

## Deliverables
- `ASTRA63_FANG_HUANG_3644_REPORT.md` (complete self-contained proof/disproof, exact statement of every proved theorem/counterexample, honest novelty tag `N0`/`N1_provisional`/`N2_provisional`, explicit machine-checked vs hand-proved separation, zero `/home/<user>` paths)
- `PRIOR_ART_FH3644.md`, `CLAIMS_SPEC.md`, `verify_fh3644.py`, `independent_recheck.py`, `mutate_fh3644.py`, `run_r4.py`, `R4.json`, `R4_logs/`, `SHA256SUMS`.
