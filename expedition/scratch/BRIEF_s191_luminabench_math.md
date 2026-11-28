# Worker Brief: `s191-luminabench-math` — Track S191 (`EXP-Q85e` + `EXP-Q85c`, Portal 235 `LuminaBench/solved-conjectures`)

## Mission & Strict Resource Constraints
- **CPU-ONLY PURE EXACT MATHEMATICS & VERIFICATION TRACK.**
- **NEVER touch GPU, CUDA, PyTorch, Hugging Face models, `epistemic_rag.sqlite`, or `track-s190-cellular-es-actquant/`** (`s190-cellular-es-gpu` holds the RTX 3080 single-loader lock!). Keep RAM `< 512 MiB`.
- **ZERO CLAUDE RULE:** Do NOT invoke `claude` anywhere. (This track is pure exact math & verification — use Python `int` / `fractions.Fraction` / `math.isqrt` / `aletheia` CLI only.)
- **Zero `unix_home_path` leaks:** Use `$HOME` or relative paths everywhere in code, JSON, and reports.

## Context Portals to Read First (Bounded Slices)
1. `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (lines 234–245: `EXP-Q85c`, `EXP-Q85e`).
2. `$HOME/Projects/expedition/scratch/PORTALS_P233_MATH_LOOP.md` (grep for `LuminaBench`, `102`, `lambda_2`, `n=37`, `Spec.lean`, `Proof.lean`, `p=3`).
3. Inspect the public repo `LuminaBench/solved-conjectures` (`gh api repos/LuminaBench/solved-conjectures --jq '{isPrivate,default_branch}'` — verify `isPrivate == false`, enumerate ALL branches & open PRs per `SOP-9`, inspect actual full-text `Spec.lean` / `Proof.lean` / problem files!).
4. Check our existing repos `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (or `Foundation-0/aletheia`) and `$HOME/Projects/math0` / `$HOME/Projects/quotient-lp-bounds` / `$HOME/Projects/incentre-lattices` / `$HOME/Projects/bayt-al-hikma` (`SOP-16` historical-corpus interposition!).

## Concrete Deliverables in `$HOME/Projects/expedition/track-s191-luminabench-exact/`
1. **Preregistration (`PREREG_W22_S191_LUMINABENCH.json`):** Lock exact falsifiable kill gates BEFORE running verification scripts:
   - **`KG-S191-1` (Zero-Shared-Code Pure-$\mathbb{Q}$ Independent Oracles for `LuminaBench/solved-conjectures` Top Targets):**
     - Independently verify from raw mathematical definitions (pure `int` / `fractions.Fraction` / `math.isqrt`, ZERO floating-point eigensolvers, ZERO shared code with Lean proofs):
       a. The **`102`-vertex rank-4 / $\lambda_2 = 17$** strongly regular / distance-regular / spectral object (exact integer adjacency matrix, exact characteristic/minimal polynomial or exact Rayleigh/Schur-complement / integer eigenvalue witness, exact degree & spectrum verification).
       b. The **`n = 37` Fourier minor** (or exact cyclotomic / $\mathbb{Q}(\zeta_{37})$ / Vandermonde / integer determinant / modular exact witness) AND any **`p = 3` Sun** / additional solved-conjecture certificates discovered in `LuminaBench/solved-conjectures` (enumerate ALL solved conjectures in the repo + non-main branches/PRs!).
     - Include **R5 Must-Fail Adversarial Controls** (e.g., 1-edge perturbation breaking $\lambda_2=17$, perturbed minor index, tampered certificate, corrupted `Spec.lean` tautology/type mismatch) proving every oracle rejects malformed claims cleanly.
   - **`KG-S191-2` (`Spec.lean` / `Proof.lean` Split & Anti-Gaming Blind-Referee Contract for `aletheia` — `EXP-Q85c`):**
     - Audit ALL Lean 4 files in `LuminaBench/solved-conjectures` for specification gaming, `sorry`, `axiom`, `native_decide` trust-boundary gaps (`CS-12`), `Spec.lean`/`Proof.lean` separation discipline, and exact theorem statement parity against the stated mathematical conjectures.
     - Build a clean, zero-dependency Python verifier module `spec_proof_referee.py` (strict `3x -I` parity, zero bare `assert` on trust paths, `O_NOFOLLOW` + `fstat` regular-file checks, deterministic JSON receipt) that enforces `Spec`/`Proof` separation, detects forbidden trust axioms (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide` flagged distinctly as kernel-vs-compiler trust boundary), checks statement hash invariance between `Spec.lean` and `Proof.lean`, and tests a **must-fail adversarial suite** (6+ concrete specification-gaming attacks: vacuous hypothesis, `Prop` type-alias smuggling, `sorry`/`axiom` smuggling, `Spec` drift, `native_decide` kernel bypass, statement weakening).
   - **`KG-S191-3` (`SOP-16` Cross-Archive & `math0` / `incentre-lattices` / `quotient-lp-bounds` Exact Operator Transfer):**
     - Check whether `LuminaBench`'s verified exact constructions (e.g., `102`-v spectral graph, `n=37` Fourier minor, pure-`Init` finite certificate patterns) have an exact algebraic/combinatorial transfer (or explicit structural obstruction per Law 5 `OWN_TERMS_FIRST`) into `Foundation-0/math0`, `Foundation-0/quotient-lp-bounds`, `Foundation-0/incentre-lattices`, or `Foundation-0/bayt-al-hikma` (`CS-25`).
2. **Comprehensive Test Suite & Reproducible Receipt:**
   - `s191_verify_all.py` + `test_s191_exact.py` passing `3x -I` parity:
     - `python3 -I -B test_s191_exact.py`
     - `python3 -I -O -B test_s191_exact.py`
     - `python3 -I -B -W error test_s191_exact.py`
   - `STAGE1_VERDICT.json` (with honest `N0`/`N1`/`N2` novelty tags, `exact` oracle class, explicit `uncompiled_source` tags if `lean` binary is absent on host, and full SHA-256 receipt of all artifacts).
   - `S191_REPORT.md` (clean, concise, `0` leaks, full exact metrics & obstructions).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s191-luminabench-exact" --safety-scan --include-host-hygiene` and confirm `PASS (0 leaks)`.
3. **Update Living Ledgers (`SOP-7`):**
   - Append concise verdict row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Update `EXP-Q85c` / `EXP-Q85e` status in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context lean (`< 350K` tokens: use `rg -n`, `<= 120L` slices, no giant dumps).
- When finished, post a `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (with `STAGE1_VERDICT.json` path + SHA-256, `KG-S191-1/2/3` verdicts, `3x -I` + `audit-check` results, and concrete `math0` / `aletheia` PR-readiness assessment) AND call `swarm_wait` in the **same final turn**!
