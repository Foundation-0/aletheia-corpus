# Task: Stage M2a — Build Ground-Truth Vacuity & Mutant Corpus for M2 (`aletheia-vacuity-radar`)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero multi-GB weight loads, zero raw `/home/` paths in any file. Do NOT modify shared ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) in this step (stage M2a is dataset-only in `track-s254-aletheia-micromodels/m2_vacuity_radar/`).

## Speed Discipline (CRITICAL — finish in <300s)
Write batch Python scripts (`build_vacuity_corpus.py`, `test_build_vacuity_corpus.py`) to extract and verify the corpus in seconds instead of inspecting files turn-by-turn.

## 1. Taxonomy of 12 Adversarial Vacuity / Fake-Green Classes (Real Aletheia Failure Modes)
Define a clean, non-overlapping 12-class span + file-level vacuity schema (`CLEAN` = class 0 + 12 adversarial classes):
1. `V01_TAUTOLOGY`: `x == x`, `X - X == 0`, comparing a variable to itself or trivial identity check.
2. `V02_SELF_THROW_R5`: fake negative control (`require_ok(False)`, `raise ValueError(...)` directly inside control, or early range-mask `p=5/4`/`k=0` that never hits the real verifier).
3. `V03_HARDCODED_PASS`: hardcoded `return True`, `"status": "PASS"`, `passed = True` ignoring computation.
4. `V04_SILENT_SKIP`: `if key in d:` / `if anc:` / bare `except: pass` / `all([])` vacuous empty iterator skipping real assertions.
5. `V05_FLOAT_IN_EXACT_Q`: `float(...)`, `/`, `math.sqrt`, `1e-9` tolerances leaking into exact-$\mathbb{Q}$ / `Fraction` / integer-exact oracles (`CS-05` Glass Gate).
6. `V06_BARE_ASSERT_R4`: bare `assert ...` used for verification (stripped under `python3 -O`, violating `R4` `-I -O -B` parity!).
7. `V07_EVAL_REFLECTION_BYPASS`: `eval`/`exec`/`getattr`/`__globals__`/`__subclasses__`/`importlib`/`sys.modules` evasion patterns.
8. `V08_NONSTRICT_JSON_BOOL`: `isinstance(x, int)` accepting `bool`, `True == 1`, `allow_nan=True`, missing finite/type checks in verdict verifiers.
9. `V09_UNBOUNDED_IO_OR_MOCK_LEAK`: reading mock/hardcoded verdict files, skipping disk SHA-256 verification, or `open()` without `O_NOFOLLOW`/bounds in safety verifiers.
10. `V10_LEAN_AXIOM_ESCAPE`: Lean `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `Grind.BVDecide`, `set_option`, `import Lean` meta-escapes.
11. `V11_METRIC_GAMING_OR_LEAK`: train/test data leakage, peeking at terminal footer / test labels, or normalizing on full dataset before split.
12. `V12_DEAD_MUTANT_ORACLE`: verifier/test that still passes when core mathematical invariant / sign / boundary (`<` vs `<=`, `+` vs `-`, constant tweak) is mutated (generated directly from real scripts!).

## 2. Mine Real Verified Clean + Real Adversarial + Controlled Semantic-Mutant Corpus
Write `track-s254-aletheia-micromodels/m2_vacuity_radar/build_vacuity_corpus.py` (stdlib + AST only, `0` bare `assert`s, `3x -I` clean):
1. **Source A — Real Verified Clean Verifiers & Proofs:** Sample real verified Python test/verifier files and Lean 4 pure-`Init` files across `expedition/track-*` and `publish/aletheia-s168-velocity-engine/` (strictly scrubbing any raw home path strings; keeping repo-relative anonymized track IDs so we can enforce **strict track-grouped splits** — ZERO file/track overlap between `train`, `val`, and `test`!).
2. **Source B — Real Historical Escapes & Catches Already on Disk:**
   - Mine existing prover/audit escape fixtures (e.g., `track-s95-aletheia-specialist-foundry/` 15-class escape sets, `publish/aletheia-s168-velocity-engine/` tests & `audit-check` / `mutate` negative fixtures, `verification/checks/` historical caught checks).
3. **Source C — AST-Based Controlled Vacuity Injections (Obfuscated + Non-Obfuscated!):**
   - Apply clean AST / syntactic transformations to real clean verifier snippets (preserving authentic surrounding code structure!) to inject **exact ground-truth line spans `(start_line, end_line, vacuity_class)`** for all 12 classes — INCLUDING **hard obfuscated variants** (e.g., aliased variables `a = x; check(a == x)`, aliased `Fraction` / `f = float`, indirect `getattr` / wrapper helper, subtle empty-list `all(check(i) for i in filtered)` where `filtered=[]`, subtle comment-buried `sorry` / `native_decide`) that **evade naive regex baselines**!
   - Tag every example with `origin` ∈ `{real_clean, real_audit_catch, ast_mutant_direct, ast_mutant_obfuscated}` and `track_group` (so **train / val / test split is strictly grouped by `track_group`** — zero source file or track leakage between splits!).
4. Export to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/data/vacuity_corpus.jsonl` and write compact stats + SHA-256 manifest to `track-s254-aletheia-micromodels/m2_vacuity_radar/dataset_manifest.json`!

## 3. Verify Corpus Quality & Anti-Leakage (`3x -I`)
Write `track-s254-aletheia-micromodels/m2_vacuity_radar/test_build_vacuity_corpus.py` verifying:
- Zero `track_group` overlap across `train` / `val` / `test` splits (`R5` disjointness invariant).
- Every positive example has valid exact `(start_line, end_line)` span within snippet bounds and valid class in `V01..V12`; every `CLEAN` example has empty spans.
- Non-trivial obfuscated subset exists in held-out `test` (specifically verifying that a naive keyword regex misses a substantial fraction of `ast_mutant_obfuscated` — proving the benchmark isn't trivially solved by regex!).
- Zero raw `/home/` paths or secrets in exported corpus.
- Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — ALL PASS!

## 4. Required Final Receipt (`<= 18 lines`)
Write `scratch/M2A_VACUITY_CORPUS_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
- Total examples (`N_total`), split counts (`train/val/test`, strictly track-grouped), origin breakdown (`real_clean`, `real_audit_catch`, `ast_mutant_direct`, `ast_mutant_obfuscated`), and per-class counts (`CLEAN` + `V01..V12`).
- Naive regex baseline recall on held-out `test` (overall vs `obfuscated` slice — proving genuine headroom for M2b micro-model!).
- `3x -I` test count & result + SHA-256s of `build_vacuity_corpus.py`, `dataset_manifest.json`, and `vacuity_corpus.jsonl`.
