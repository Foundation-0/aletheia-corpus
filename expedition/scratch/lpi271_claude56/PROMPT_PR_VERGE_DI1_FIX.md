Task: Pure compiler/formal-verification systems PR on `Foundation-0/verge` (working directory `/tmp/verge_di1_fix_wt`, clean branch `fix/di1-gate-and-falsifiable-oracles` off `origin/main`).
You previously audited `Foundation-0/verge` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/AUDIT_VERGE_DAG_OPUS56.md`.
Implement Items 1 and 4 (plus the CI KeyError fix if present on `main`) cleanly, conservatively, and with full backwards compatibility for existing passing suites!

Scope (strictly bounded, do NOT change published synthetic M3 ratios in Item 2 yet and do NOT do Item 3 library-wide factoring yet - those are separate PRs):
1. **Item 1 (P0 Soundness - Close Live DI-1 Gate in `verge/lean_axiom_auditor.py`):**
   - Enforce `efTotal < baseTotal` (strict decrease, matching `lean/VergeCore/ReverseMath.lean:94-95`) in addition to axiom subset.
   - Check per-theorem axiom subset matched by declaration name + statement digest (so a pure theorem B cannot silently absorb `Classical.choice` just because baseline theorem A already used it).
   - Cover private/synthesized theorems and local `def` bodies in cost/axiom accounting so proofs cannot hide inside a `def` or unreferenced private theorem.
   - Add deterministic adversarial unit test fixtures (rejecting empty candidate, changed statement, larger candidate, theorem B newly using `Classical.choice`, tainted private theorem, proof hidden in a `def`; admitting one genuinely smaller, axiom-clean candidate).
2. **Item 4 (P1 Falsifiability - Fix Synthetic Oracles in `verge/reverse_math.py` and `verge/ef_compression.py`):**
   - Make `check_proof_term` verify real step/axiom matching so `0 = 1` labeled `ADD_COMM` or any mislabeled step is rejected.
   - Make the `S_N` symmetry check test ALL adjacent transpositions `(i, i+1)` (so `x0 + x1` fails at `N=3`).
   - Make synthetic nulls run a real bounded factoring search rather than hardcoding `delta_k = -k_def`, and add a planted factorable-null test proving the null control can fail when factoring actually works.
   - Fix any `KeyError` on `unused_hypotheses` in workflows if present on this branch.
3. **Verification (CPU-friendly: do NOT run multi-core `lake build` while another Lean build may be active; run pure Python tests + 3-mode R4 parity):**
   - ZERO bare `assert`s in new/edited Python code (use explicit `if not ...: raise AssertionError(...)` or `unittest`).
   - Run full existing Python test suite + new regression tests in ALL 3 R4 modes:
     `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (must pass identically with 0 warnings).
   - Verify existing `verge` CLI commands (`python3 -I -B -m verge.cli ...`) still pass cleanly.
4. **Commit & Draft PR (DO NOT push or call `gh pr create` unless clean; wait - commit cleanly on branch `fix/di1-gate-and-falsifiable-oracles` with author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` and write an `apros`-clean PR body draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/PR_VERGE_DI1_BODY.md` gated with `verify_apros_gate.py --dupes` `0F/0W`, `em=0 en=0`!):**
   - Actually, DO NOT push from inside the worker (we will inspect and push from coordinator cleanly!). Just commit locally on `fix/di1-gate-and-falsifiable-oracles`, gate the PR draft with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/PR_VERGE_DI1_BODY.md`, and write a concise <=25L receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/RECEIPT_VERGE_DI1_FIX.md` with commit SHA, diff stat, 3-mode test counts, and `apros` gate result.
Zero em dashes or en dashes. Zero internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`) in commits, code comments, or PR body.
