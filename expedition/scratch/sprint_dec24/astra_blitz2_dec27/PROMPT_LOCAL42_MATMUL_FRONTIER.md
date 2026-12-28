# LOCAL42 — Exact Bilinear Matrix Multiplication Frontier (4x4 over Z, 3x3 over Z, Rectangular & Symmetric)

You are a frontier algebraic-complexity mathematician and high-performance C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_matmul_frontier/`
with final clean release inside `deliverable/`. Do NOT touch any file outside your workspace.
**Environment rules:** `CUDA_VISIBLE_DEVICES=""` (GPU is paused), `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.

## Mission: Break Long-Standing Exact Bilinear Matrix Multiplication Rank & Addition Records
Attack the highest-impact exact bilinear complexity problems using high-speed C++17 flip-graph search (Kauers-Moosbauer / Arai-Ichikawa-Hukushima), symmetry-constrained ansatzes, Hensel lifting (`F_2 -> Z/2^m Z -> Z`), and common-subexpression / linear-program additive complexity minimization:
1. **Moonshot A — `4x4` general MatMul over `Z` (and `F_2`):**
   - Strassen (1969) = 49 products over `Z`; AlphaTensor (2022) = 47 over `F_2` and 49 over `Z`; AlphaEvolve (2025) = 48 over `C` (using complex coefficients).
   - Attack **`<= 48` products over `Z`** (or exact minimal-denominator `Q` / `Z[1/2]` / `Z[i]`!) via `F_2` 47-product flip-graph walks + exact Hensel lifting to `Z/2^m Z -> Z`, AND attack **`<= 46` products over `F_2`** OR new minimum-addition records at 47 products over `F_2`!
2. **Moonshot B — `3x3` general MatMul over `Z`:**
   - Laderman (1976) = 23 products over `Z` (50-year barrier!).
   - Attack **`<= 22` products over `Z` / `F_3` / `F_2`** AND simultaneously push the **exact minimum-addition record at 23 products** over `Z` and `F_2` (and `3x3` skew-symmetric / triangular / `4x4` symmetric MatMul!).
3. **Guaranteed High-Impact Record Targets — Rectangular & Structured MatMul over `Z` and `F_2`:**
   - Attack `<3,3,4>`, `<3,4,4>`, `<3,3,5>`, `<3,4,5>`, `<4,4,5>`, `<2,4,4>`, and **`4x4` symmetric MatMul** (`<4x4 sym>`) over `Z`, `F_2`, and `F_3` — checking published best known ranks (Sedoglavic's table / AlphaTensor / Kauers-Moosbauer / Fawzi et al.) carefully so every claimed improvement is honestly documented!

## Exact Verification & Deliverable Requirements (Zero Shortcuts)
1. **100% Exact Algebraic Verification:** Every bilinear scheme `(U, V, W)` MUST verify the exact tensor identity `sum_{r=1}^R U_{r} \otimes V_{r} \otimes W_{r} = T` over the exact ring (`Z`, `Q`, `F_2`, or `F_3`) across ALL tensor coordinates, plus exact evaluation on exhaustive or basis-complete matrix pairs, plus exact additive circuit verification (straight-line program computing exact `C = A B` with zero floating-point error!).
2. **Independent Verification Stack:**
   - C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror`) exact verifier + search engine.
   - Independent Python exact oracle (`int` / `fractions.Fraction`) running cleanly in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) with negative tamper-rejection tests.
   - `Init`-only Lean 4.37.1 (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) formally certifying every verified tensor identity and straight-line addition circuit; check with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`.
3. **Honest Novelty Accounting:** Explicitly state which results strictly beat published tables (cite exact prior best and author/year), which tie published ranks with strictly fewer additions/nonzeros, and which are certified exact baselines. Never overclaim!
4. **Hygiene & Receipt:**
   - Clean all `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` from `deliverable/` BEFORE generating `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
   - Clean `deliverable/README.md` passing `verify_apros_gate.py deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero em dashes).
   - Write concise receipt (<=40 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_matmul_frontier/ASTRA_LOCAL42_RECEIPT.md`.
