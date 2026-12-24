Build, verify, and ship a clean, stdlib-only **Gate-G4 Tightness-Witness, Semantic-Mutant Diagnostic Classifier, and Frozen-Definition SHA-256 Pinning** upgrade as a pull request on `Foundation-0/verge` (branch `feat/gate-g4-semantic-mutant-classifier`).

### Strict Engineering & Hygiene Rules
1. Clone `Foundation-0/verge` freshly into `/tmp/verge_gate_g4` from `main`, inspect existing layout (`verge/`, `tests/`, `studies/`), and create branch `feat/gate-g4-semantic-mutant-classifier`.
   - Do NOT modify `tests/test_lean_axiom_auditor.py` or `lean/` (keep ZERO merge conflict with open PR #18 and ZERO `lake build`!). Add a dedicated new module (e.g. `verge/gate_g4.py`) and new test file (`tests/test_gate_g4_classifier.py`) plus `studies/gate_g4_semantic_classifier/`!
2. Pure Python stdlib ONLY (`re`, `json`, `hashlib`, `pathlib`, `tempfile`, `dataclasses` / `typing`). ZERO third-party imports, ZERO floating-point arithmetic, ZERO bare `assert`s in verifier scripts (`python3 -I -B`, `-I -O -B`, and `-I -B -W error` MUST execute identically with `failures=0` and bit-identical JSON cert!).
3. **External Writing (`apros` / Hygiene):**
   - Direct, clear engineering prose (author: Ahraz Arifuddin).
   - ZERO internal tracking IDs (`Rank *`, `EXP-*`, `SOP-*`, `LPI-*`, `P560`, `P562`, `SilicaMine`, `Track S*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO AI/vendor/CLI mentions or `Co-Authored-By` trailers anywhere in code, docs, commit messages, or PR body!

### Technical Design & 4 Verification Pillars

#### Pillar 1 — Frozen-Definition SHA-256 Pinning (`freeze_definitions` / `verify_frozen_definitions`)
- Parse Lean 4 source files cleanly (stripping `--` line comments, nested `/- ... -/` block comments, and string literals so comments never fool the parser!).
- Extract canonical normalized bodies of named `def`, `structure`, `inductive`, and `abbrev` declarations (collapsing irrelevant whitespace while preserving exact token/operator structure) and compute deterministic SHA-256 digests (`frozen_defs_manifest`).
- Verify `verify_frozen_definitions(lean_text, manifest)`:
  - Returns `PASS` on formatting/comment-only edits that leave mathematical definitions unchanged,
  - Kills **100%** of silent definition-weakening mutations (changing `<=` to `<`, changing a constant `2` to `1`, swapping `+` to `-`, dropping a conjunct `∧`, redefining a predicate to `True`, or deleting a pinned `def`!) with typed finding code `FROZEN_DEF_DRIFT` or `FROZEN_DEF_MISSING`.

#### Pillar 2 — Executable Gate-G4 Tightness-Witness & Non-Vacuity Classifier (`classify_theorem_tightness`)
- Analyze Lean 4 `theorem` / `lemma` signatures (with comment/string stripping) and classify proof/statement health into exact typed diagnostic classes:
  - `CLEAN_NON_VACUOUS`: binds concrete variables/hypotheses with an equality or sharp inequality witness and no vacuity signatures,
  - `VACUOUS_FALSE_HYP`: hypothesis explicitly contains `False`, `0 = 1`, `n < 0` on `Nat`, or contradictory equality `a ≠ a` / `h : P ∧ ¬ P`,
  - `TRIVIAL_CONCLUSION`: conclusion is literally `True`, `a = a`, or `P → P` with unused value/prop binders,
  - `WEAKENED_SPEC`: conclusion dropped from equality `=` or sharp bound to weak `True` / tautology, or replaced with `sorry` / `admit` / `axiom`,
  - `MISSING_TIGHTNESS_WITNESS`: theorem asserts an inequality bound (`≤` / `<` / `≥`) without a paired equality/sharpness witness theorem in the same module (when `require_tightness_witness=True`),
  - `UNPROVEN_ESCAPE`: contains `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, or `implemented_by` outside comments/strings.
- Crucially: verify **ZERO missing-import false kills** (a clean self-contained Pure-Init theorem without `import Mathlib` MUST classify as `CLEAN_NON_VACUOUS`, NEVER misclassified as an import failure!).

#### Pillar 3 — Adversarial 10-Class Semantic-Mutant Kill Benchmark (`10/10` = `100%` Kill Rate, `0%` False Positives!)
Build a deterministic standalone verifier `studies/gate_g4_semantic_classifier/verify_gate_g4.py` emitting `GATE_G4_CLASSIFIER_CERT.json` (sorted keys, zero timestamps) testing:
- **4 Clean Positive Controls** (including Pure-Init zero-import theorems, nested `/- sorry -/` comment traps, whitespace/comment reformats of frozen defs, and paired inequality + sharpness-witness modules): **4/4 `PASS` (`0` false positives!)**.
- **10 Distinct Semantic Mutants** (each injected into an isolated clean module):
  1. `M01` Silent frozen-def constant tamper (`FROZEN_DEF_DRIFT`),
  2. `M02` Silent frozen-def predicate weakening to `True` (`FROZEN_DEF_DRIFT`),
  3. `M03` Deleted frozen definition (`FROZEN_DEF_MISSING`),
  4. `M04` Vacuous `False` hypothesis (`VACUOUS_FALSE_HYP`),
  5. `M05` Vacuous `Nat` contradiction `h : n < 0` (`VACUOUS_FALSE_HYP`),
  6. `M06` Trivial conclusion `True` (`TRIVIAL_CONCLUSION`),
  7. `M07` Trivial reflexivity `x = x` with unused hypothesis (`TRIVIAL_CONCLUSION`),
  8. `M08` Unmatched inequality bound missing tightness witness (`MISSING_TIGHTNESS_WITNESS`),
  9. `M09` Hidden `sorry` in proof body (`UNPROVEN_ESCAPE`),
  10. `M10` Hidden `axiom` declaration (`UNPROVEN_ESCAPE`).
  Confirm **10/10 (`100%`)** killed with exact typed diagnostic class!

#### Pillar 4 — Repo Integration, Tests, `SHA256SUMS`, `audit-check` & PR
1. Run `studies/gate_g4_semantic_classifier/verify_gate_g4.py` under `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming `failures=0` and bit-identical `GATE_G4_CLASSIFIER_CERT.json`.
2. Add `tests/test_gate_g4_classifier.py` and run BOTH `python3 -B tests/test_gate_g4_classifier.py` AND `python3 -B tests/test_verge_independent.py` confirming `0` regressions!
3. Write concise `studies/gate_g4_semantic_classifier/README.md` (`apros` prose, author: Ahraz Arifuddin, zero internal IDs) and `SHA256SUMS` (`sha256sum -c SHA256SUMS PASS`).
4. Run `$HOME/.local/bin/aletheia audit-check /tmp/verge_gate_g4/studies/gate_g4_semantic_classifier` AND `$HOME/.local/bin/aletheia audit-check /tmp/verge_gate_g4/verge/gate_g4.py` (`status=PASS`, `0` leaks, `0` bare asserts, `0` pycache!).
5. Commit cleanly (ZERO AI trailers!), push `feat/gate-g4-semantic-mutant-classifier` to `Foundation-0/verge`, open PR via `gh pr create`, and write a concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/verge_gate_g4_pr_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `PY_3X_CHECKS`, `POSITIVE_PASS`, `MUTANT_KILL_RATE`, `CERT_SHA256`, `TESTS_STATUS`, `SHA256SUMS_STATUS`, and `AUDIT_CHECK`.
