ALETHEIA-SCOPE: pure-lean

# Pure-Mathematics Frontier Strike: Generic $d$-Rigidity of Complete Multipartite Graphs (`solved-conjectures#3657`, Jung–Lew)

You are conducting an adversarial, rigorous, exact-arithmetic pure-mathematics investigation of open problem `1337isnot1337/solved-conjectures#3657` (Jung–Lew: which complete multipartite graphs $K_{n_1,\dots,n_k}$ are generically $d$-rigid in $\mathbb R^d$?).

Work strictly inside your working directory:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/`

## Phase 1: Exact Problem & Primary Literature Excavation (No Title-Memory!)
1. Fetch the full issue text and any comments from `1337isnot1337/solved-conjectures#3657` via `gh issue view 3657 -R 1337isnot1337/solved-conjectures --comments`.
2. Download and read the exact primary paper(s) cited in `#3657` (Jung–Lew and relevant prior art: Bolker–Roth 1980 on complete bipartite graphs $K_{m,n}$, Whiteley coning theorem, Tay–Whiteley, Kalai / Connelly / Jordán / Cruickshank–Jackson–Tanigawa, and any recent arXiv papers on $d$-rigidity of complete multipartite graphs) into `prior_art_sources/`. Record exact theorems, definitions, and open cases in `PRIOR_ART_JL3657.md`.
3. Pin the exact mathematical question, every quantifier ($d \ge 1$, $k \ge 3$, part sizes $n_1 \ge n_2 \ge \dots \ge n_k \ge 1$, generic bar-and-joint $d$-rigidity in $\mathbb R^d$ = rigidity matrix rank $d|V| - \binom{d+1}{2}$ for $|V| \ge d+1$, vs global rigidity or redundant rigidity if mentioned) in `CLAIMS_SPEC.md`.

## Phase 2: Adversarial Exact-Rational Exploration & Proof Attack
1. **Exact-rational rigidity-matrix & stress-space laboratory (ZERO floats!):**
   - Remember: a graph $G=(V,E)$ with $|V| \ge d+1$ is generically $d$-rigid in $\mathbb R^d$ iff there exists a rational configuration $p : V \to \mathbb Q^d$ whose exact bar-and-joint rigidity matrix $R_d(p) \in \mathbb Q^{|E| \times d|V|}$ has exact rank $d|V| - \binom{d+1}{2}$ (sufficiency by a SINGLE exact rational witness $p$ — or exact rank over $\mathbb F_p$ by Schwartz–Zippel lower bound, then lifted/checked over $\mathbb Q$ for certified witnesses!).
   - Conversely, non-rigidity requires an exact structural obstruction (e.g., Bolker–Roth / algebraic self-stress / projective-quadratic / vertex-count / $k$-part stress-dimension lower bound holding for ALL $p \in \mathbb R^{d|V|}$, NOT merely a finite-point check!).
   - Probe boundary parameter tuples $(d; n_1,\dots,n_k)$ systematically (starting with $d=2,3,4,5,6$, $k=3,4,5$, small & intermediate part sizes) to test every existing conjecture in Jung–Lew, detect any subtle edge-case counterexample, or isolate the exact boundary separating rigid vs flexible complete multipartite graphs!
2. **Aim for a Complete, Unconditional Theorem (or Sharp Counterexample + Repaired Classification):**
   - Exploit exact algebraic and combinatorial rigidity reductions:
     - **Whiteley Coning Theorem:** $G * K_1$ is $(d+1)$-rigid iff $G$ is $d$-rigid (directly reduces any part $n_i = 1$!).
     - **Exact Stress-Space Decomposition / Bolker–Roth Homological Algebra:** Compare $\dim \mathcal S_d(K_{n_1,\dots,n_k})$ (quadratic surfaces / $S^2(\mathbb R^{d+1})$ / multipartite stress subspaces) against the Maxwell defect $\binom{d+1}{2} + |E| - d|V|$.
     - **Henneberg-0 / Vertex-Addition, Edge-Splitting (Henneberg-1), Gluing, and $d$-Rigidity of Subgraphs** to construct exact inductive proofs covering ALL $(d; n_1, \dots, n_k)$ above the sharp threshold, AND exact universal stress/motion constructions covering ALL $(d; n_1, \dots, n_k)$ below the threshold!
   - If the full classification for all $(d, k, n_1, \dots, n_k)$ can be proved unconditionally: PROVE EVERY CASE cleanly, rigorously, with zero handwaving and zero hidden gaps!
   - If a specific sub-regime hits a genuine wall (e.g., a subtle boundary family for high $d$): isolate the exact minimal remaining obstruction honestly (`Law 4`), prove the strongest unconditional theorem covering every resolved regime, and test whether any conjectured bound in `#3657` is actually falsified by an exact rational witness!

## Phase 3: Zero-Float Verification, Independent Rechecker, Mutation Suite & 3x R4 Parity
1. Build TWO independent, zero-shared-code exact-arithmetic Python scripts (`int`, `fractions.Fraction`, `math.isqrt` — zero floats, zero bare `assert`s):
   - `verify_jl3657.py`: verifies every algebraic identity, boundary witness (exact rational rigidity-matrix ranks via exact Gaussian elimination / Bareiss / Fraction over $\mathbb Q$, exact universal stress-space lower bounds, Bolker–Roth base cases, coning/Henneberg base witnesses, and any counterexample witnesses).
   - `independent_recheck.py`: independently re-derives and checks all claims using distinct algorithms/formulations (e.g., exact modular rank / stress-kernel nullspace verification + exact polynomial/quadratic stress verification over $\mathbb Q$) with ZERO imports from `verify_jl3657.py`.
2. Build `mutate_jl3657.py`: adversarial mutation harness that mutates witnesses, rank targets, stress vectors, edge sets, and verifier checks — targeting `100%` kill rate (`0` survivors, `0` crashes).
3. Build `run_r4.py` and execute full 9/9 R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` across all 3 scripts: exit 0, empty stderr, byte-identical stdout across modes), saving `R4.json` and `R4_logs/`.
4. Generate `SHA256SUMS` covering all deliverable files (excluding logs/scratch) and confirm `sha256sum -c SHA256SUMS` passes `100%`.

## Deliverables
- `OPUS60_JUNG_LEW_3657_REPORT.md` (complete self-contained mathematical proof/disproof, exact statement of every proved theorem/lemma/counterexample, honest novelty tag `N0`/`N1_provisional`/`N2_provisional`, explicit separation of machine-checked vs hand-proved steps, zero `/home/<user>` paths)
- `PRIOR_ART_JL3657.md`, `CLAIMS_SPEC.md`, `verify_jl3657.py`, `independent_recheck.py`, `mutate_jl3657.py`, `run_r4.py`, `R4.json`, `R4_logs/`, `SHA256SUMS`.
