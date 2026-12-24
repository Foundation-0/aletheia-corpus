# Pure-Init Lean 4.36.0 Formalization: Master-Key Spectral Defect, Binary Witt Pole-Cap Jump, & Sparse Rationality

## Objective
Formalize and verify in **Pure-`Init` Lean 4.36.0** (zero Mathlib, zero `sorry`/`admit`/`native_decide`/custom axioms, `lake build` + `leanchecker -v` + `leanchecker --fresh` RC=0) the three concrete mathematical theorems unlocked by our HARD layer-peeling of `openai/math` PR #10:

1. **Bare Master Key & Sharp Spectral Defect (`SpectralDefectKey.lean`)**:
   - Square-completion + $k^2$-scaling torsion-free injectivity engine (from `key.txt`): over an ordered ring / $\mathbb{Q}$, prove the algebraic square-completion lower bound $\frac{\|z\|^2}{u} + h\|z + kUv\|^2 \ge \frac{h\|kUv\|^2}{1+hu}$ and deduce that if $\inf_z \le \frac{h(k^2 D(v) + C k)}{1+hu}$ for unbounded $k$ with $U^*U > D$, then $v = 0$ (torsion-free injectivity).
   - Sharp spectral defect cost for $k$ missing modes in a $d$-mode PSD Gram witness: prove the exact sharp lower bound $\frac{2 k c^2 (d+2)}{d - k + 2}$ (with tightness witness!) and the 2nd-moment full-rank detection criterion ($\sum (\lambda_i - c)^2 < c^2$ forces full rank, plus the flag double-count sandwich $2m \le W \le m + \mathcal{Q}$).
2. **Binary Witt Translation Pole-Cap Threshold Jump (`WittPoleCapJump.lean`)**:
   - Read the exact derivation and elimination data in `scratch/portals/openai_math_pr10/astra_hard_peel/HARD_PEEL_1K_REPORT.md` and `probe_key_transfer.py` / `probe.json`.
   - Formalize the graph-restriction / pole-cap theorem proving the exact threshold jump from $\lceil 4g/3 \rceil$ (finite charts only) to $\lceil 7g/5 \rceil$ (with pole cap), including exact general lower/upper bounds for all $g \ge 1$ and checked witnesses where needed.
   - Cross-check compatibility with our existing Witt bounds if present in `Foundation-0/math0` (optional reference only; keep this library self-contained Pure-`Init`).
3. **Sparse Rationality & Weighted Dependence (`SparseRationalityAndWeighted.lean`)**:
   - Formalize the sharp threshold theorem: coverage $\times$ lower density $> 1/2$ forces rationality (finite-index / degree-1 collapse), plus the explicit sharp boundary witness at $1/2$ (matching $\mathbb{Q}(i)$ splitting density $1/2$).
   - Formalize the weighted dependence separation criterion $4\beta(\sum |v_i|\sqrt{R_i})^2$ (squared / exact rational form avoiding floats!).

## Input References (READ-ONLY — DO NOT MODIFY OR DELETE SIBLING DIRS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/key.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/HARD_PEEL_1K_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/probe_key_transfer.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/probe.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/opus_manuscript_peel/MANUSCRIPT_386_HARD_PEEL.md`

## Output & Verification Requirements
- Work exclusively inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/master_key_trio_lean/`. NEVER delete or modify any sibling directories!
- Create a clean Pure-`Init` Lean 4.36.0 package (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, `SpectralDefectKey.lean`, `WittPoleCapJump.lean`, `SparseRationalityAndWeighted.lean`, `CheckAxioms.lean`).
- Run `lake build` with `-DwarningAsError=true` (zero warnings, zero `sorry`), then run `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (capture RC=0 output).
- Write a companion exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier `verify_master_key_trio.py` (ZERO floats, ZERO `math`, ZERO bare `assert`s — raise explicit `RuntimeError` on failure), run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical SHA-256 hashes.
- Stage a clean git commit (DO NOT push or open PR) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_master_key_trio/` on branch `feat/master-key-spectral-defect-witt-threshold` from `https://github.com/Foundation-0/math0.git`, placing files under `master-key-spectral-defect-witt-threshold/` with a crisp mathematical `README.md` (ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO `.lake`/`.olean` tracked, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
- Write concise `<=30`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/master_key_trio_lean/RECEIPT.md` summarizing theorem counts, exact formulas proved, `#print axioms`, `leanchecker` RC, R4 SHA-256, and staging commit SHA.
