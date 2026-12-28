# Local Codex Astra Blitz #8: OpenAI Dec-25 Math Papers (Papers 1–7) Sharp Formal Extension & Open-Seam Crack (CPU-Only + Standalone `Lean 4.37.1`)

## Mission
Building directly on the success of Local Astra #1 (which proved a sharp $2^n - n - 1$ minimal-colouring extension of OpenAI Dec-25 Paper 8 with 132/132 axiom-free Lean 4.37.1 theorems), inspect the remaining **OpenAI Dec-25 breakthrough math papers (Papers 1–7)** locally archived under `$HOME/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/` (and any related notes under `scratch/sprint_dec24/`), identify the **SINGLE SHARPEST UNPROVED EXTENSION, TIGHTENING, CONVERSE, OR COUNTEREXAMPLE-BOUNDARY THEOREM** hiding inside Papers 1–7 (explicitly NOT repeating Paper 8's multiquadratic cube gluing!), prove it **universally** in standalone **`Lean 4.37.1` (`import Init` ONLY)**, verify with TWO zero-shared-code exact Python oracles, and seal a PR-ready `deliverable/` for `Foundation-0/math0`!

## Strict Host & Hygiene Rules
- **CPU ONLY, ZERO GPU / ZERO ML TESTING** (`CUDA_VISIBLE_DEVICES=""`).
- Cap threads to **2 threads max** (`OMP_NUM_THREADS=2`).
- **NO Mathlib `lake build`!** Build ONLY a clean standalone `Init`-only Lean 4.37.1 project (`<500 MiB` RAM), verified with `lake build --wfail`, `#print axioms` (0 `sorry`, 0 custom axioms; aim for axiom-free `Init` proofs wherever possible!), AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`).
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/`. NEVER modify files in `portal_openai_math_dec25/`.

## Step 1: Primary-Source Triage Across Papers 1–7 (`T^0` Only!)
Read the actual LaTeX/source/notes of Papers 1–7 under `$HOME/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/` (and check what our earlier analyses already formalized so you go **STRICTLY BEYOND** prior work!).
Look specifically for **sharp algebraic / combinatorial / number-theoretic / spectral / extremal bottlenecks** where a Paper 1–7 proof uses a non-tight constant, an unoptimized finite step, a one-directional implication that actually admits an exact iff characterization, an unstated sharp counterexample at the boundary hypothesis, or a finite-case construction that generalizes to an exact infinite family!

## Step 2: Prove the Sharp Extension + Minimal Boundary Counterexamples
1. State the exact new theorem (universal quantifier — NOT just a finite check!), its exact converse / sharpness witness (showing every hypothesis or constant is tight!), and its exact line-level relation to the source paper (exact SHA-256 of the source file checked!).
2. Verify EVERY theorem, equivalence, and boundary counterexample with **TWO zero-shared-code exact Python oracles** (`int` / `fractions.Fraction`, zero float literals, zero bare `assert`s, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).

## Step 3: Standalone `Lean 4.37.1` (`import Init`) Formal Proof + `leanchecker --fresh`
Build a clean standalone `Init`-only Lean 4.37.1 package inside `local8_openai_papers1to7_extension/deliverable/lean/`:
- Prove the complete universal theorem + sharpness/optimality counterexamples + concrete checks.
- Verify `lake build --wfail` (0 warnings), `#print axioms` (0 `sorry`, 0 custom axioms), AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!

## Step 4: PR-Ready Deliverable & Receipt
Stage `deliverable/` (`README.md`, `FINDINGS.md`, `REPORT.md`, `SHA256SUMS` 100% OK, `replay.sh`, dual Python oracles, Lean proofs, `apros --dupes --strict` `0/0` on all 3 markdown docs, honest `N0`/`N1`/`N2 candidate` attribution, and `SOP-27` Why-Peel!) and write a crisp receipt at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local8_openai_papers1to7_extension/ASTRA_LOCAL8_RECEIPT.md`.
