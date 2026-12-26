You are shipping a clean-room, Pure-`Init` Lean 4 (`v4.36.0`, `[]` axioms, ZERO Mathlib) study PR to `Foundation-0/quotient-lp-bounds` formalizing finite trie-parameter thresholds for the Proposition A.1 bit-packing inequality of Yingchareonthawornchai and Zuzic (arXiv:2612.15100v1, *Constant-Time Dynamic Dictionaries Need Randomness*), together with exact `cellChangesFrom` memory-edit additivity on finite cell-probe arrays.

## Primary Inputs (Read-Only Reference)
- `$HOME/Projects/expedition/scratch/portal689_dynamic_dict/PORTAL689_EXCAVATION.md` (read §3 and §4 carefully)
- `$HOME/Projects/expedition/scratch/portal689_dynamic_dict/verify_portal689_cell_probe.py` (inspect exact `I7` and `F_bookkeeping` formulas so Lean definitions match the exact arithmetic!)
- Also read `$HOME/.agents/skills/apros/SKILL.md` for external prose style (British spelling, concise, direct, zero stock intros, zero AI/vendor/model mentions, zero internal IDs like `Portal 689`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `HWI-*`, `K-*`).

## Hard Constraints & Hygiene
1. Clone `https://github.com/Foundation-0/quotient-lp-bounds.git` into `$HOME/.cache/aletheia-work/quotient_lp_prop_a1` (NEVER `/tmp` or SSH). Create branch `studies/dynamic-dict-prop-a1-thresholds` from `origin/main`. Inspect existing `studies/` layout (e.g. recent studies in `quotient-lp-bounds`) so directory structure, `lakefile.toml`/`lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`, and CI compatibility match repo conventions seamlessly.
2. Put all files under `studies/dynamic-dict-prop-a1-thresholds/`:
   - `lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lakefile.toml` (Pure `Init`, ZERO Mathlib or external deps)
   - `DynamicDictPropA1/Basic.lean` (exact `Nat` bit-length / `clog2` / `log2` / power-of-two helpers proved without `propext`, `Quot.sound`, or `Classical.choice`)
   - `DynamicDictPropA1/PropA1.lean` (exact `trieOK c j l` / `Prop` formulation matching `I7`; sharp boundary failure witnesses at `c = 2, j = 569` and `c = 3, j = 2092`; structural `∀ j ≥ 570, ∀ l, ...` proof for `c = 2` via exact `Nat` / `Nat.log2` monotonicity bounds — AND if clean, symbolic structural proof for `c = 1` or certified finite window plus structural tail for `c = 1` and `c = 3` at `j ≥ 2093`!; plus exact headroom `Φ` monotonicity / peaking lemmas on integer ratios)
   - `DynamicDictPropA1/CellChanges.lean` (exact `cellChangesFrom` edit-count operator on finite memories `Fin S → Nat` or fixed-length lists/arrays: identity, symmetry / triangle inequality, disjoint-support additivity, single-cell overwrite increment/decrement laws, and cache-replay preservation identities)
   - `DynamicDictPropA1/Audit.lean` (imports all modules, lists `#print axioms` on every public theorem proving `[]` — zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`)
   - `verify_prop_a1_thresholds.py` (standalone exact-`int`/`fractions.Fraction` Python verifier, ZERO bare `assert`s, checks all `Prop A.1` thresholds `c ∈ {1,2,3}` through `j < 4096`, sharp witnesses `{1: None, 2: 569, 3: 2092}`, structural monotonicity inequalities, and `cellChangesFrom` exhaustive cases; writes deterministic JSON cert without wall-clock noise or prints deterministic summary + sha256)
   - `README.md` (written in Ahraz Arifuddin's voice per `apros`: crisp problem statement citing arXiv:2612.15100v1 Prop A.1 and cell-probe memory bookkeeping, exact quantitative threshold findings `N ≥ 2^570` for `c = 2` and `N ≥ 2^2093` for `c = 3`, theorem table, and reproduction commands)
   - `SHA256SUMS` (sorted `sha256sum` over all study files excluding `SHA256SUMS` itself; verify `sha256sum -c SHA256SUMS`)
3. **CRITICAL Lean 4 `[]`-axiom discipline:**
   - Avoid `omega`, `simp` lemmas, `decide` on `Prop` where `propext` leaks, or `Classical` — test early with `lake env "$HOME/.local/bin/leanchecker" --fresh DynamicDictPropA1.Audit` AND check `#print axioms` output so EVERY exported theorem reports `does not depend on any axioms`!
   - Always serialize Lean builds via `flock /tmp/lean_build.lock bash -lc 'lake build && lake env "$HOME/.local/bin/leanchecker" --fresh DynamicDictPropA1.Audit'` (NO `-j 1` on `v4.36.0`). Require ZERO warnings and ZERO errors (`RC=0`).
4. **3× Python Parity + Safety Audit:**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `verify_prop_a1_thresholds.py` and verify bit-identical deterministic output across all 3 runs (`0` warnings, `0` bare `assert`s).
   - Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check --safety-scan --lean-audit --allow-project-import DynamicDictPropA1 studies/dynamic-dict-prop-a1-thresholds` (no `-I`) and confirm `PASS` (0 secrets, 0 host paths, 0 internal IDs, 0 `pycache`).
5. **Commit, Push, PR, & Cleanup:**
   - Configure repo-local git author: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` trailers!
   - Commit cleanly, push `origin studies/dynamic-dict-prop-a1-thresholds`, open PR against `Foundation-0/quotient-lp-bounds` using `gh pr create --base main --head studies/dynamic-dict-prop-a1-thresholds --title "..." --body-file - <<'EOF'` (in `apros` prose, zero internal IDs, zero AI/model mentions, zero host paths).
   - Immediately remove `$HOME/.cache/aletheia-work/quotient_lp_prop_a1` after push + PR creation (`rm -rf`).
6. **Compact Receipt (`<= 20` lines):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quotient_lp_prop_a1_pr_receipt.txt` with exact key=value lines:
   `REPO=Foundation-0/quotient-lp-bounds`, `BRANCH=...`, `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `LEAN_AXIOMS=[]`, `LEAN_WARNINGS=0`, `LEANCHECKER_RC=0`, `PY_CHECKS=...`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `WORKTREE_CLEANED=YES`, `VERDICT=PASS`.
