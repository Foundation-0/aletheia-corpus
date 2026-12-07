# R2 Closure Receipt: `google-deepmind/formal-papers` Staged Verifier Fix & Hygiene Package (`gdm-pr-r2-fix`)

- **Date (UTC):** `2026-12-05`
- **Role / Scope:** Surgical Lean `4.36.0` + Python R2 remediation closing `3/3 P1` and `11/11 P2` from `$HOME/Projects/expedition/verification/reports/AUDIT_GDM_FORMAL_PR_R1_DEC05.md` (`$0.00` spend, local staging ONLY — **ZERO pushes, PRs, or issues** on `google-deepmind/formal-papers`).
- **Upstream Anchor:** `https://github.com/google-deepmind/formal-papers` (`Apache-2.0`, `isPrivate: false`, untouched clean checkout `main @ 642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, Lean `v4.36.0`).
- **Companion Live Anchor (P1-3):** `https://github.com/google-deepmind/formal-papers-2025` (`main @ bfaa4f13b7518d350b03f1062732c77e95c9d9bc`).
- **Google CLA / Policy Gate:** Held locally pending R2 delta audit and PI confirmation of Google CLA status (`https://cla.developers.google.com/`).

---

## 1. Updated Staged Artifacts (`$HOME/Projects/expedition/scratch/upstream_prs_gdm/`)

| File | Lines | Bytes | SHA-256 | `audit-check` |
| :--- | :---: | :---: | :--- | :---: |
| `formal-papers-verifier.patch` | `1,280` | `59,178` | `ac77f20fc275691d2b3677f321bfe563e3d1c4e1c8b9cf8f197d0d3172fe726f` | **PASS** (`0` leaks, `0` CRLF) |
| `GDM_FORMAL_PAPERS_PR_DRAFT.md` | `87` | `12,676` | `b67ba7330339d22cbe3e2bb79b8ab4762bd995ebacfd3e19d6ed00556ffa4af8` | **PASS** (`0` leaks, `0` CRLF) |
| `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` | `38` | `4,801` | `5d2496b4a176bf14eb9c5614fb4d3f60a5c6e3b77fd5daf9646068c6b8bb395b` | **PASS** (`0` leaks, `0` CRLF) |

Diff stat on clean `main @ 642cfe616f`: `8 files changed, 1010 insertions(+), 80 deletions(-)` (`PaperLib/Meta/{Audit,StyleAudit,VacuityAudit}.lean`, `scripts/{check_source_options,pre_commit,test_check_source_options,test_meta_audit,test_pre_commit}.py`).

---

## 2. Exact Closure Matrix (`3/3 P1 + 11/11 P2`)

### Blocking Findings (`3/3 P1 CLOSED`)

| ID | Finding | Fix Applied & Verification |
| :--- | :--- | :--- |
| **P1-1** | `peelSpecBinders` false-positive regression on legitimate `P → False` negation theorems (`VacuityAudit.lean:212-230`). | Added `isNegationArrow` (`!b.hasLooseBVar 0 && (b0.isConstOf ``False \|\| (← whnfD b0).consumeMData.isConstOf ``False)`) to **both** the direct `.forallE` arm and the `whnfD` arm of `peelSpecBinders`. Added positive tests `valid_neg_arrow` (`#sr_check_nonvacuous`, `#sr_check_idiomatic`, `#sr_witness`) and `valid_neg_alias` (`MyFalse := False`) in `scripts/test_meta_audit.py` — all pass (`rc=0`), while vacuous `1 = 2 → 3 = 4`, `MyEq`, etc. remain rejected (`rc=1`). |
| **P1-2** | 5th bypass: guillemet-escaped attributes (`@[«implemented_by» my_impl]`, compiling & returning `42` in Lean `v4.36.0`) and compiler imports (`import «Lean»`) returned `{}` in `scripts/check_source_options.py`. | Added `_unmask_guillemets` (restoring closed `«...»` interiors only outside comments/strings while preserving exact offsets), `_iter_attr_token_matches` (matching bare and exact `«tok»` attribute names across soundness, registration, and `in_papers` megatheorem attributes), `_SOUNDNESS_GUILLEMET_BYPASS_RE` (`«skipKernelTC»`, `«ofReduceBool»`, `«trustCompiler»`, `«maxHeartbeats» 0`), and guillemet-aware `_DIRECT_COMPILER_IMPORT_RE` (`import «Lean»`, `import «Lake»`, `import «Mathlib».«Lean»`). Verified `15` new adversarial negative tests in `test_check_source_options.py` + `test_pre_commit.py` guillemet check + **`0` hits across all `84,004` non-Meta `PaperLib` files** (incl. all `83` guillemet-containing files). |
| **P1-3** | Dead `toc-v021a009` path (`HTTP 404` post-`bfaa4f13b7`) in `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` §3. | Re-verified live `formal-papers-2025 @ bfaa4f13b7`: updated title and §3 to cite `journals/toc-v021a010/README.md` lines `27–28` (`Papers/toc-v021a010.lean` vs. `Papers/toc_v021a010/`). |

### Non-Blocking Hardening & Documentation Notes (`11/11 P2 CLOSED`)

| ID | Finding | Fix Applied |
| :--- | :--- | :--- |
| **P2-1** | `isAbsurdEq` distinct-constructor / field recursion ignored `Prop` proof irrelevance (`Or.inl h1 = Or.inr h2`, `Exists.intro 1 h1 = Exists.intro 2 h2`). | Guarded the inductive constructor block in `isAbsurdEq` with `!(← isProp (← inferType lhsW))` (protecting both distinct-constructor and same-constructor field checks). Added `valid_or_eq` and `valid_exists_eq` positive regression tests (`rc=0`). |
| **P2-2** | Qualified attribute argument FP (`@[inherit_doc Foo.extern]`) and unclosed nested bracket tail truncation (`depth > 1`) in `check_source_options.py`. | Rejected dot-preceded attribute tokens (`tok_start > 0 and unmasked[tok_start - 1] == "."`) in `_iter_attr_token_matches`, advanced `span_start = i + 1` on depth-1 `[`, and flushed `depth >= 1` tails in `_iter_attribute_top_level_spans`. Added positive tests (`Foo.extern`, `Foo.«extern»`, `«Foo».«extern»`) and negative unclosed-bracket test (`@[simp [foo, implemented_by bar`). |
| **P2-3** | Five bounded detector gaps (`∀ _n : Nat, 1 = 2`, `Fin 0`, `True ∧ True`, `True ↔ False`, `True = False`). | Closed all five cleanly in `VacuityAudit.lean` (`canonicalCoreWitness?` for `Nat`/`Int`/`Bool`/`String`/`True`/`PUnit` + non-dependent `isTriviallyTrueProp` domain; `Fin 0`; recursive `And` tautology check; `Prop` `Eq` & `Iff` true-vs-absurd checks). Added all `5` negative regression tests plus `valid_empty_forall_hyp` positive guard (`∀ _x : Empty, 1 = 2` passes `rc=0`) and documented the bounded scope in `PR_DRAFT.md`. |
| **P2-4** | `PR_DRAFT.md` overstated CI `KernelCheck.lean` coverage (`lean_action_ci.yml` runs `pre_commit.py --fast` and does not invoke `kernel-check`). | Clarified exact CI vs. non-`--fast` `pre_commit.py` `KernelCheck.lean` invocation scope in `GDM_FORMAL_PAPERS_PR_DRAFT.md`. |
| **P2-5** | `PR_DRAFT.md` template structure & verification checklist parity with `.github/pull_request_template.md`. | Restored full `.github/pull_request_template.md` sections (`Summary` fields, all `5` `Licensing & Attribution` items with unchecked Google CLA `[ ]`, all `6` `Verification Checklist` items with explicit CI-deferred/N/A annotations, and `Formalization Notes / Caveats`). |
| **P2-6** | `test_meta_audit.py` omitted `-D` flags in `_run_lean` and omitted `weak.linter.*` options. | Shared `_LAKEFILE_LEAN_OPTS` (all `13` `lakefile.toml:7-20` `[leanOptions]`, including `autoImplicit=false`, `warningAsError=true`, and `weak.linter.*`) across both `_compile_meta_modules` and `_run_lean`. |
| **P2-7** | `_assert_each_error` required tag, decl name, and needle on one `error:` line. | Added `_extract_error_blocks` grouping multi-line Lean `error` diagnostics into single normalized blocks (excluding warnings/info) plus dedicated unit test `test_extract_error_blocks_handles_multiline_diagnostics`. |
| **P2-8** | Subcase and corpus-filter figure precision across PR draft & receipts. | Verified exact counts programmatically: `test_check_source_options.py` (`5` methods, `52` subcases), `test_meta_audit.py` (`7` methods: `100` Lean checks [`97` core + `3` isolated reruns] + `1` parser unit test), `test_pre_commit.py` (`18` methods), total `103/103`; full `84,004`-file corpus breakdown (`947` `_SOUNDNESS_KEYWORDS`, `83` guillemet-containing, `1,568` `has_candidate`, `77,070` broader keyword/attribute files, `0` hits). |
| **P2-9** | Hygiene issue §2 mis-attributed missing `.jsonl` enforcement and omitted `AGENTS.md` §1 no-umbrella rule. | Rewrote §2 to lead with `AGENTS.md:10` prohibiting umbrella `.lean` modules (proposing removal/splitting or explicit exemption of `BoundedExpansion.lean`) and accurately stating that `check_annotations.py`/`pre_commit.py` currently only flag orphan `.jsonl` on deletion. |
| **P2-10** | Hygiene issue §1 over-cited `scripts/doctor.py:210-211, 1116` and two `>100`-col Lean lines (`VacuityAudit.lean:118`, `StyleAudit.lean:86`). | Narrowed `doctor.py` citation in §1 to line `22` (runnable quickstart) and wrapped both Lean lines; verified `over_100=0` across all non-import lines of `Audit.lean`, `VacuityAudit.lean`, and `StyleAudit.lean`. |
| **P2-11** | `#sr_verify_against` contract documentation, `spec_ho`/`spec_let`/`opaque` test coverage, and strict internal receipt scope. | Documented exact `.default`-transparency / `levelParams.length` / `Prop`-only contract in `PaperLib/Meta/Audit.lean` docstring and `PR_DRAFT.md ## Formalization Notes / Caveats`; added `spec_ho`, `spec_let`, and `opaque` tests in `test_meta_audit.py`; kept internal receipts strictly outside `scratch/upstream_prs_gdm/`. |

---

## 3. Full Deterministic Verification Matrix (`0` Regressions, `$0.00` External Push)

| Gate | Command / Scope | Observed Result |
| :--- | :--- | :--- |
| **Clean Patch Apply & Untouched Checkout** | `git reset --hard HEAD` (`642cfe616f`) + `git status --short` + `git apply --check formal-papers-verifier.patch` | **PASS:** `STATUS_AFTER_RESET: 0`, `CLEAN_APPLY_CHECK=PASS`, `git diff --cached --check` clean |
| **Lean `4.36.0` `lake build` (`LEAN_NUM_THREADS=2`)** | Isolated `lake build` of `PaperLib.Meta.{Compat,Audit,VacuityAudit,StyleAudit}` with all `13` `lakefile.toml` `[leanOptions]` | **PASS:** `Build completed successfully (10 jobs)`, `0` warnings, `0` `sorry`, `0` custom axioms |
| **Independent Kernel Replay (`leanchecker --fresh`)** | `lake env leanchecker --fresh` on `PaperLib.Meta.{Compat,Audit,VacuityAudit,StyleAudit}` | **PASS (`4/4`):** `rc=0` on all `4/4` modules |
| **Full Python + Lean `unittest` (`3x -I` Matrix)** | `PYTHONDONTWRITEBYTECODE=1 python3 {-I -B, -I -O -B, -I -B -W error} -m unittest discover -s scripts -t scripts -p "test_*.py"` | **PASS (`3/3` modes):** **`103/103 OK`** (`19.895s` / `21.817s` / `18.795s`, `0` skipped, `0` warnings) |
| **`pre_commit.py --fast` & `formalization_yaml.py`** | Patched `8`-file working tree | **PASS:** `pre-commit: PASSED (4 check(s))`; `Import DAG clean (0 cycles, 0 layer violations; 3 affected module(s))`; `OK formalization.yaml` |
| **Full `PaperLib` Corpus False-Positive Scan** | Fork-parallel `check_source_options.forbidden_tokens(..., check_headers=True, in_papers=False)` across all `84,004` non-Meta `.lean` files | **PASS (`0/84,004` FPs):** `SOUNDNESS_CANDS=947`, `BROADER_8KW_CANDS=77070`, `GUIL_FILES=83`, `HAS_CAND=1568`, **`HITS=0`** (`361.38s`) |
| **Line-Length Hygiene (`AGENTS.md` §6)** | Automated `<= 100`-col check on `PaperLib/Meta/{Audit,VacuityAudit,StyleAudit}.lean` | **PASS:** `over_100=0` on all `3/3` modified `.lean` files |
| **Safety & Host-Hygiene Audit (`audit-check`)** | `aletheia audit-check --safety-scan --include-host-hygiene` + leak regex + CRLF check on `scratch/upstream_prs_gdm/*` and this receipt | **PASS (`4/4`):** `0` leaks, `0` safety findings, `0` host paths, `0` internal IDs in publishable artifacts, `0` CRLF, `0` `__pycache__` |
