ALETHEIA-SCOPE: pure-lean

> **INCREMENTAL EXECUTION CADENCE (MANDATORY):** Do NOT spend a single long monologue thinking before writing files. Within the first 3 minutes, finish reading `./inputs/2612.39689v1.txt` and start writing `./WORKING_NOTES.md` plus an executable exact-rational Python probe `./verify_gd_lower_bound.py`. Every 4–5 minutes, run Python and persist concrete results on disk. Reserve the final 8 minutes for `3x R4` verification and writing the complete `./OPUS14_GD_LOWER_BOUND_REPORT.md`.

# Pure-Mathematics Why-Peel & Frontier Sharpening: Randomized First-Order Query Complexity in Nonconvex Optimization (`arXiv:2612.39689v1`)

Work strictly CPU-only, pure mathematics and exact Python arithmetic. DO NOT run `lake build` or `leanchecker` in this run (no Lean compilation processes during active workstation tasks; pure-text `.lean` formalization blueprints or exact mathematical proofs are welcome, and exact Python verification is required).

## Isolated T^0 Source Files (Read Directly From `./inputs/`)
- `./inputs/2612.39689v1.txt` (verbatim extracted text of Zhou, Liu, Suzuki, "Gradient Descent is Optimal for Nonconvex Optimization when d >= 7", submitted 2026-12-23, cs.CC, SHA-256 `379d5251efe3385f02f0ce56de49bbcc16e081b9818c69654fd2e41c1ae3478d`)
- `./inputs/2612.39689v1.pdf` (original PDF, SHA-256 `e423eb35a5ebf9b32bd09be576c16176c8128ee4bb9a96aad68e7fd164989998`)

## Core Problem Statement
Zhou, Liu, and Suzuki prove (Theorem 7) that for every Hölder smoothness exponent $\beta \in (0, 1]$ and every dimension $d \ge 7$, any randomized first-order oracle algorithm finding an $\varepsilon$-stationary point ($\|\nabla f(x)\| \le \varepsilon$) of a function $f : \mathbb{R}^d \to \mathbb{R}$ with $L$-Hölder continuous gradient ($\|\nabla f(x) - \nabla f(y)\| \le L\|x-y\|^\beta$) and initial gap $f(x_0) - \inf f \le \Delta$ with probability at least $1/2$ requires
$$C_{d,\beta}(\varepsilon, 1, 1) \ge c_\beta \, \varepsilon^{-\min\{(d-1)/3,\, (1+\beta)/\beta\}}$$
first-order queries.
- At $\beta = 1$: gradient descent achieves $O(\varepsilon^{-2})$ and matches the lower bound for $d \ge 7$ (resolving Bubeck–Mikulincer 2020 Section 5 Question 2 negatively for $d \ge 7$), whereas randomized trapping beats gradient descent for $d < 2 + 1/\beta = 3$.
- That leaves the **exact open regime $d \in \{3, 4, 5, 6\}$ at $\beta = 1$** (and more generally $2 + 1/\beta \le d < 4 + 3/\beta$), plus the **dimension threshold factor $1/3$ in $(d-1)/3$** and the **geometry of the recursive time-partition tree**!

## Strict Research Directives (Recursive Why-Peel + Exact Obstruction / Sharpening)

### 1. Line-by-Line Forensic Audit of Lemmas 2–12 & Theorem 7
Read `./inputs/2612.39689v1.txt` completely. Verify every single inequality, constant, and exponent in:
- Recursive time-partition tree construction and leaf-counting progress measure ($N = \Theta(S)$)
- Lemma 2 (Normalization), Lemma 3 (Scale estimates), Lemma 4 (Locality of oracle replies), Lemma 5 (Regularity and initial gap), Lemma 6 (Localization of small gradients, $\delta = 1/4096$)
- Lemma 9 (One-query bounds), Lemma 11 (Progress required for success), Lemma 12 (Candidate queries), and Theorem 7 / Corollary 8.
Flag ANY hidden assumption, constant slack, boundary gap, or edge case (and verify if the proof as written is completely airtight or contains any repairable gap!).

### 2. Why-Peel to Bedrock: Where Exactly Does `d >= 7` and `(d-1)/3` Come From?
Peel the proof step by step until you hit exact mathematical bedrock:
- Isolate the exact algebraic inequality that produces the denominator `3` in `(d-1)/3` and the lower threshold `d >= 7` (why not `d >= 5` or `d >= 6`? Is it a 3-way trade-off among bump radius, Lipschitz/Hölder scaling, and tube/slab codimension, or an artifact of the tree branching / orthogonal subspace allocation?).
- **PUSH FOR A GENUINE BREAKTHROUGH:** Test whether the proof's own recursive time-partition / zero-chain / subspace-hiding mechanism can be sharpened to:
  (a) **Lower the critical dimension** below $d = 7$ (e.g., prove $\Omega(\varepsilon^{-2})$ for $d = 6$ or $d = 5$, or improve $(d-1)/3$ to $(d-c_0)/\alpha$ with $\alpha < 3$ for some $\beta$ or $d$), **OR**
  (b) Prove a **sharp structural obstruction theorem** showing why the recursive time-partition tree / local-bump family *cannot* beat exponent $(d-1)/3$ (or pinning the exact Pareto frontier of valid tree-parameter exponents via exact linear programming in $\mathbb{Q}$!), AND determine whether an alternative geometric construction (e.g., tighter packing, non-dyadic branching, or adaptive random-walk drift) breaks the barrier!

### 3. Compact Riemannian Manifold Transfer (Pure Differential Geometry)
Analyze how Theorem 7 transfers from $\mathbb{R}^d$ to a compact smooth Riemannian manifold $(M^d, g)$ with bounded sectional curvature $|K| \le \kappa$ and positive injectivity radius $r_{\mathrm{inj}} > 0$ (canonical case: round sphere $S^d$ or $SO(n)$):
- Prove whether local normal charts immediately yield the exact same exponent $\min\{(d-1)/3, (1+\beta)/\beta\}$ for all sufficiently small $\varepsilon \le \varepsilon_0(d, \beta, \kappa, r_{\mathrm{inj}})$ with explicit curvature-distortion constants, AND identify the exact geometric regime where compactness / finite diameter / nonzero curvature actually alters first-order query complexity (e.g. non-small $\varepsilon$ or trapping algorithms on $S^d$ for $d \in \{3,4,5,6\}$).

### 4. Exact-Arithmetic Combinatorial & Exponent-LP Verifier (`3x R4`)
Write a zero-float exact Python (`int`, `fractions.Fraction`) verification script `verify_gd_lower_bound.py` that:
1. Solves the exact rational exponent-optimization linear program governing the recursive time-partition construction (verifying symbolically/exactly that the paper's chosen exponents satisfy every Lemma 2–12 constraint AND proving either a strictly better valid feasible point in $\mathbb{Q}$ or an exact Farkas dual certificate proving optimality of $(d-1)/3$ within the proof's constraint polytope!).
2. Verifies exact rational bounds for the finite-depth discrete tree recurrence, leaf-counting progress inequality, and one-query probability/counting inequalities across nontrivial parameter tuples, PLUS negative controls (mutated exponents or violated constraints must be rejected!).
3. Passes `3x R4` exact parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s, byte-identical output, 0-byte stderr).

### 5. Deliverables
Write a clear, complete mathematical report `./OPUS14_GD_LOWER_BOUND_REPORT.md` containing:
- Verdict (`SHARPENED_BOUND` vs `FARKAS_TIGHT_IN_FAMILY` vs `GAP_FOUND` + exact theorem statements with proofs)
- Complete forensic lemma-by-lemma audit of `2612.39689v1`
- Exact rational Farkas certificate or strictly improved exponent/dimension theorem
- Riemannian manifold ($S^d$) transfer theorem with explicit curvature constants
- `3x R4` verification output and exact SHA-256 of `verify_gd_lower_bound.py`
- Pure-`Init` Lean 4.37.1 formalization blueprint (ready for a follow-on Lean build once the workstation is free).
