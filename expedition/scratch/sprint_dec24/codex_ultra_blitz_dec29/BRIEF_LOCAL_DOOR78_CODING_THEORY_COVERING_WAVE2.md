# Frontier Ultra Blitz — Classical Linear/Additive Quantum Codes, Constant-Weight Binary Codes A(n, d, w), & Non-Binary Covering Codes K_q(n, R) (Exact Zero-Float Constructions, Terwilliger SDP / Split-Inequality Upper Bounds & Pure-Init Lean 4.37.1)

You are an elite extremal coding theorist, algebraic combinatorics researcher, semidefinite optimization specialist, and Lean 4 formalization engineer. You have full local compute (`CPU`, `Python`, `C/C++/gcc/g++`, `Lean 4.37.1` at `lean` / `lake` / `$HOME/.local/bin/leanchecker`, network read access to public coding-theory world tables).

## Workspace & Hard Resource Guardrails
- Write all code, certificates, logs, verifiers, Lean files, and the final report inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door78_coding_theory_covering_wave2/`
- **STRICT HOST RESOURCE SAFETY (DO NOT OOM THE MACHINE):**
  - Keep peak RSS strictly `<= 2.5 GiB` at all times! Never allocate giant dense matrices or spawn more than `2` parallel CPU threads (`OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`, `MAX_WORKERS=2`).
  - Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Mission: Real, Exact, Zero-Float World-Record Breakthroughs Across Four High-Impact Coding-Theory Tables
Fetch the LIVE current world-record baselines (recording exact retrieval UTC timestamp, URL, and SHA-256 of fetched pages/tables in `sources/`) and attack BOTH **lower bounds (explicit constructions)** AND **upper bounds (exact zero-float rational dual certificates)** across:

1. **Brouwer's Binary Constant-Weight Codes $A(n, d, w)$** (`https://www.win.tue.nl/~aeb/codes/Andw.html`, e.g. $n \le 28, d \in \{4, 6, 8, 10\}$):
   - **Upper bounds:** Implement exact zero-float rational **Schrijver / Terwilliger-algebra 3-point block-diagonal SDP** (or Gijswijt–Mittelmann–Schrijver 4-point / split-Johnson refinements) on the Johnson scheme $J(n, w)$. Solve in floating-point (e.g. `scipy`/`cvxpy`/custom dual interior-point in C/Python) and **project + certify strictly over exact $\mathbb{Q}$ (`fractions.Fraction` / integer LDLᵀ Sylvester positivity)** so the final upper bound is 100% zero-float exact! Target open gaps where $A(n, d, w)$ has room between best known lower and upper bounds (`n = 17..28`).
   - **Lower bounds:** Search cyclic / dihedral / $\mathrm{PSL}(2, p)$ / wreath-product / automorphism-group orbit packings + exact clique/ILP/branch-and-bound in C/C++ (`-O3`) to construct explicit constant-weight codes strictly beating Brouwer's published lower bounds! Verify every codeword's weight $w$ and pairwise Hamming distance $\ge d$ using pure-`int` exact bitwise arithmetic (`0` floats).

2. **Kéri's Covering Codes $K_q(n, R)$** (`https://www.sztaki.hu/~keri/codes/` — binary $K_2(n, R)$, ternary $K_3(n, R)$, quaternary $K_4(n, R)$, quinary $K_5(n, R)$, and mixed covering codes $K(n_1, n_2; R)$):
   - Note: An earlier study in this lab already proved $K_2(27, 2) \ge 380,750$, $K_4(8, 1) \ge 2,737$, and $K_4(10, 1) \ge 35,031$. Do NOT duplicate those three; target **NEW** open parameters across $q \in \{2, 3, 4, 5\}$ and mixed covering codes!
   - **Lower bounds:** Exact rational/integer sphere-covering excess, linear-programming + Gomory/Chvátal–Gomory integer cuts, **exact split-inequality / parity / subcode excess systems** (Östergård–Blass–Kéri / Habsieger–Plagne / van Wee refinements) certified with explicit nonnegative rational dual multipliers so the lower bound is verified in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic!
   - **Upper bounds:** Construct explicit cyclic / quasi-cyclic / coset / amalgamated covering codes strictly reducing published upper bounds in Kéri's tables, verified by 100% exhaustive exact integer ball-coverage checks!

3. **Grassl's Linear Codes $[n, k, d]_q$ & Additive Quantum Codes `[[n, k, d]]_q`** (`https://www.codetables.de/` for $q \in \{2, 3, 4, 5, 7, 8, 9\}$):
   - **Lower bounds (explicit codes):** Use fast C/C++ (`-O3`) search over **constacyclic, quasi-twisted (QT), double-circulant, bordered-circulant, and additive Hermitian-self-orthogonal codes** over $\mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_8, \mathbb{F}_9$ with **100% exact minimum distance verification** (exact Brouwer–Zimmermann algorithm with full information-set enumeration proof — NEVER heuristic/Monte-Carlo distance!). Check any candidate directly against LIVE `codetables.de` bounds AND verify all secondary derived codes (shortening, puncturing, extending, Construction X/XX/X3)!
   - **Upper bounds / Exact obstructions:** Check if exact rational Delsarte/Griesmer/MacWilliams + integer split inequalities sharpen any open upper bound on `[n, k, d]_q` or `[[n, k, d]]_q`!

4. **Structural Exact-Operator Generalization (Why-Peel / Infinite-Family Theorem):**
   - Look for an **infinite-family exact theorem** (e.g., an exact parametric lower bound on $K_q(n, 1)$ or $K_q(n, 2)$ for all prime powers $q$, or a closed-form Terwilliger/Johnson/Hamming SDP dual certificate family) that explains WHY your finite improvements work and strictly beats published literature bounds across an infinite parameter family!

## Verification, Formalization & Zero-Slop Discipline
1. **Pure-`Init` Lean 4.37.1 Formalization (`CodingTheoryCert.lean`):**
   - Write a self-contained pure-`Init` Lean 4.37.1 module `CodingTheoryCert.lean` (NO Mathlib imports, `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`) formally proving the core exact mathematical machinery:
     - Exact dual soundness of nonnegative rational LP / block-diagonal Cholesky-LDLᵀ PSD certificates for Johnson/Hamming distance distributions;
     - Exact Hamming-ball covering excess & split-inequality lower-bound theorems (including any new infinite-family theorem!);
     - Exact Brouwer–Zimmermann minimum-distance lower-bound soundness and Hermitian-self-orthogonal additive quantum code stabilizer commutativity;
     - Machine-checked finite witness theorems for flagship records.
   - Compile with `lean -j1 -M 1500 -DwarningAsError=true CodingTheoryCert.lean` (check `host_resource_guard.py --status` first and keep RAM low!) and confirm `RC=0` with zero warnings!
2. **Independent Zero-Float Exact Python Verifier (`verify_coding_covering_exact.py`) + 3x R4 Parity (`run_r4.py`):**
   - 100% pure-stdlib Python (`int`, `fractions.Fraction`, `math.isqrt`, `hashlib`, `json`) — ZERO floats, ZERO bare `assert`s (raise explicit `ValueError`), ZERO external library dependencies!
   - Must independently verify EVERY claimed new lower bound, upper bound, infinite-family identity, and obstruction certificate directly from saved JSON/text witness files (never trusting solver summaries!).
   - Include a comprehensive **mutation-rejection suite** (corrupting weights, distances, dual signs, LDLᵀ pivots, covering radii, matrix ranks, and arithmetic bounds) confirming `100%` of mutations are rejected!
   - Run full **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical stdout SHA-256 across all 3 modes. Save `SHA256SUMS` covering all scripts, certificates, Lean files, and reports, and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
3. **Honest Novelty Accounting (`N0` / `N1` / `N2` / `OBSTRUCTION`):**
   - Default `N0` unless strictly beating the live fetched world table (`Andw.html`, `sztaki.hu/~keri/codes/`, `codetables.de`, plus arXiv/literature sanity check). Log exact table URL, UTC retrieval date, old value, new certified value, and exact delta for every single row.
   - Do NOT include internal jargon (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, host `[REDACTED_SECRET:unix_home_path]` paths, or model/CLI names) in the report or code!

## Required Output Deliverable
Write a comprehensive, crystal-clear final report to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door78_coding_theory_covering_wave2/DOOR78_CODING_THEORY_COVERING_WAVE2_REPORT.md`
containing:
- Executive scorecard of all strict `N1` records (constant-weight $A(n, d, w)$, covering codes $K_q(n, R)$, linear $[n, k, d]_q$, quantum `[[n, k, d]]_q`), any infinite-family theorems, and exact `OBSTRUCTION` proofs;
- Exact live prior-art baselines with URLs and retrieval timestamps;
- Full reproduction commands, `3x R4` SHA-256 + mutation counts, and `CodingTheoryCert.lean` theorem index and Lean `4.37.1` compile receipt.
