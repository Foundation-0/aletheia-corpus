# LPI-378 Track 3 (Math): Blind Exact-Integer / Phi-adic / Finite-Quotient Identity & Obstruction Discovery Engine

You are executing **Track 3 (Math)** of the Anti-Prior Discovery Program for `Foundation-0/math0`: building a genuinely **representation-blind mathematical discovery engine** that strips standard base-10 / Archimedean / associative coordinate priors, searches across alien exact charts, and extracts formally verified new quantitative bounds, structural dualities, or sharp obstructions.

## Non-Overlap Scope (Stay Strictly Orthogonal!)
Other concurrent strikes already cover (a) 3D Kalmanovich-Nivasch line-all-even geometry, (b) OpenAI Dec 25 Papers 2/7/8, and (c) porting `continuum`'s pi-keystone benchmarks directly to phi. Make THIS strike **strictly orthogonal & deeply algebraic/combinatorial**: focus on **blind exact-integer, $\varphi$-adic (Zeckendorf/Ostrowski/Lucas), finite-quotient ($\mathbb{Z}/m\mathbb{Z}$ period lattices), and left-distributive Laver-table ($A_m$) structure & obstruction discovery**!

## Core Scientific Objective (Blind Chart-Destruction Search -> Decode -> Formalize)
Why do humans and frontier models hit identical mathematical walls? Because we search inside textbook coordinate charts (base-2/base-10 carry arithmetic, Euclidean norms, associative rings, symmetric ansätze). Break this wall mechanically:

1. **Build a Fast Blind Multi-Chart Exact Search Engine (`src/blind_chart_search.cpp` + Python harness, CPU-only, `<= 4` threads):**
   Operate simultaneously across **THREE alien exact arithmetic charts** PLUS **matched control charts** (base-2, base-3, base-10, Pell $1+\sqrt{2}$, Tribonacci/plastic $\rho$):
   - **Chart A ($\varphi$-adic / Zeckendorf / Ostrowski / $\mathbb{Z}[\varphi]$ chart):** Non-adjacent Fibonacci/Lucas digital representations, carry-free Zeckendorf automata, Sturmian/Beatty quotient differences, and $\mathbb{Z}[\varphi]$ norm-form residues.
   - **Chart B (Finite-Quotient & Period-Lattice chart):** Exact modular towers $\mathbb{Z}/m\mathbb{Z}$, generalized Pisano/Lucas period-collapsing GCDs (extending the exact phenomenon $g_n = \gcd(U_n, U_{n-1}-1)$), non-averaging / progression-free / Zeckendorf-sumset extremal sets in finite quotients, and Hensel lifting obstructions.
   - **Chart C (Left-Distributive Laver-Table Quotient Tower chart):** Classical finite Laver tables $A_m$ of order $2^m$ ($a * 1 \equiv a + 1 \pmod{2^m}$, left-distributive $a*(b*c)=(a*b)*(a*c)$), their finite-width coherent binary-mask projections, composition idempotents, and period-spectrum interactions with $\varphi$-adic / modular masking!

2. **Blind Discovery Protocol (Search FIRST, Interpret SECOND — Zero Hand-Recalled Textbook Filler!):**
   - Run genuine blind enumerative / branch-and-bound / SAT-style exact search over unlabeled invariants, extremal subset densities, finite-width mask partitions, and quotient obstructions across Charts A, B, and C, comparing hit rates, tightness, and exact structural anomalies against the matched control charts (base-2, base-3, base-10, Pell, Tribonacci).
   - **Mandatory Concrete Breakthrough Bar:** Discover and prove **at least ONE genuinely non-trivial, exact, previously unformalized quantitative theorem, sharp extremal family, cross-chart structural isomorphism, or minimal sharp obstruction** that *emerges directly from the blind multi-chart search* (for example:
     - a sharp exact theorem on **Zeckendorf / Ostrowski non-carry / sumset / Beatty extremal bounds or obstructions** distinguishing $\varphi$ strictly from Pell/Tribonacci/rational controls, AND/OR
     - an exact **finite-width Laver-table $A_m$ maximal-mask partition / idempotent / quotient-period structural theorem or sharp obstruction** — verifying and extending finite-width $A_m$ exact combinatorics for $m=1..5+$ without large-cardinal assumptions, AND/OR
     - a sharp exact **cross-chart transfer & obstruction law** showing precisely WHICH algebraic invariants survive chart destruction between $\varphi$-adic, $\mathbb{Z}/m\mathbb{Z}$ period lattices, and Laver $A_m$ quotients and WHICH break sharply at an exact minimal counterexample!).
   - **Honest Novelty Audit (`Law 4`):** Check local prior art in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` (e.g., `eim1_pure_math_opus56/`, `astra_eim1_bare_chip_and_laver/`, `phi_keystone_continuum_strike/`) so every theorem is honestly tagged (`N0` confirmed classical / `N1` refined or unified / `N2` genuinely new exact structure or sharp bound) with zero duplication!

3. **Zero-Shared-Code Exact Oracle + Lean 4 Machine-Checked Proof:**
   - Write an independent zero-shared-code exact-integer / `fractions.Fraction` Python verification script (`deliverable/verify_exact_oracle.py`) verifying every discovered identity, extremal table, matched-control separation, and counterexample independently of the C++ search engine!
   - Formalize the discovered theorem(s) and obstruction(s) unconditionally in **Lean 4** (`deliverable/lean/AntiPriorChartObstruction.lean` — inspect local toolchain via `which lean lake leanchecker` and configure a self-contained project):
     - Must pass `lake build` AND `leanchecker --fresh` with **ZERO `sorry`**, ZERO `native_decide`, ZERO `Float`, ZERO `#eval`/`#reduce`, and ZERO `Classical.choice` leakage!
     - Aim for a substantial, rock-solid suite of machine-checked structural theorems (not trivial arithmetic `rfl` padding!).
   - Must pass strict 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`, byte-identical JSON output).

4. **Recursive Why-Peel (`T1-T4` False-Bedrock Sieve):**
   - Write `deliverable/WHY_PEEL_AND_THEOREMS.md` documenting the exact blind search discovery trace, isolating **which exact invisible textbook assumption** blinded standard base-10/associative/Archimedean approaches, and running the mandatory `T1-T4` false-bedrock sieve down to proven bedrock.

## Deliverables Required in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/deliverable/`
- `FINDINGS.md` (`<= 40 lines`: exact claims, Law-4 novelty tags, verbatim formulae, matched-control separation numbers, Lean theorem count, `file:line` anchors)
- `README.md` (clean public-ready documentation; ZERO `/home/` paths, ZERO internal IDs like `LPI-*`/`Track S*`/`SOP-*`, ZERO model/vendor/CLI names, ZERO em-dashes U+2014)
- `WHY_PEEL_AND_THEOREMS.md`
- `src/` (C++17 blind multi-chart search engine + Python harness)
- `run_all.py` & `verify_exact_oracle.py` (3-mode R4 parity, zero bare `assert`)
- `lean/` (complete Lean 4 project passing `lake build` & `leanchecker --fresh`)
- `results.json`
- `SHA256SUMS` (all deliverable files, NO binaries, NO `.lake/` caches, NO `__pycache__/`; verify `sha256sum -c SHA256SUMS` exits `0`).
