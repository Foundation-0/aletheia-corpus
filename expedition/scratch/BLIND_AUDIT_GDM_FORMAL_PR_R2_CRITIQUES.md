# Blinded External Panel Critiques — `google-deepmind/formal-papers` Pre-Submit Gate (`R2`)

- **Audit ID:** `AUDIT-GDM-FORMAL-PR-R2`
- **Date (UTC):** `2026-12-05T22:48Z`
- **Directive:** `council-gdm-pr-r2` (`#6908`, `SOP-11` / `SOP-23` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` external push/submit)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`61` L, `7,470` B, `sha256:bc3dbf757ad8afcc3261573a441c34a31d2b95424d921eb1aa84362b94d68957`, zero reviewer model/vendor/tier/CLI mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/gdm_pr_r2_audit/r2/snap/` (`chmod -R a-w`, `formal-papers-verifier.patch @ ac77f20fc275691d`, `GDM_FORMAL_PAPERS_PR_DRAFT.md @ b67ba7330339d22c`, `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md @ 5d2496b4a176bf14`, `GDM_FORMAL_PR_R2_CLOSURE_RECEIPT.md @ e1c5934defcc957d`, `repo_baseline/` & `repo_patched/` at `main @ 642cfe616f`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `408.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 540`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `b96f50cc68419976a91c3998d510c5a249b7afbb90264480c6dd9e5a314b603b` (`53` L, `9,291` B)
- **Raw Verdict:** `FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 3`) — *Note: Host deterministic execution **refuted `hermes P1-1`** (`valid_or_eq` / `valid_exists_eq` pass `#sr_check_nonvacuous` and all `103/103` `unittest` checks across `-I -B`, `-I -O -B`, and `-I -B -W error` because `⟨h1, h⟩` elaborates to `@And.intro P (Or.inl h1 = Or.inr h2) h1 h`, embedding `h2` explicitly in the proof term `Expr`!). Confirmed `hermes P2-1` (internal receipt line range `:212-230` -> `:256-285`), `P2-2` (`48` `subTest`s + `4` inline assertions = `52` test assertions), and scoped `P2-3` (`register_option` rejected in core Lean without `import Lean`; Mathlib `register_*` macros tracked as non-blocking pre-existing hardening note).*

`````markdown
VERDICT: FIX_REQUIRED
COUNTS: P0=0 | P1=1 | P2=3

P0
None.

P1

[P1-1] R2 accept-suite theorem is rejected by the gate it is asserted to pass — receipt's `103/103` and PR-draft test matrix are false
  Where: `repo_patched/scripts/test_meta_audit.py:384-392` (`valid_or_eq`, `valid_exists_eq`) vs `repo_patched/PaperLib/Meta/VacuityAudit.lean:305-329` (`findUnusedExplicitPropHyps`) and `:343-346` (`#sr_check_nonvacuous` calls it before `checkNonVacuousSignature`).
  Root cause: `#sr_check_nonvacuous` rejects any explicit `Prop` binder absent from the beta-reduced proof *term*. `PaperLib.Meta.Compat.exprUsesFVar` is pure (`Expr → FVarId → Bool`, called without `←` at `:327` and `:210` of `StyleAudit.lean`), so it cannot see fvar *types*. In the new positive regressions the second hypothesis occurs only in the type of a later hypothesis:
    theorem valid_or_eq (P Q : Prop) (h1 : P) (h2 : Q) (h : Or.inl h1 = Or.inr h2) : P ∧ (Or.inl h1 = Or.inr h2) := ⟨h1, h⟩
    #sr_check_nonvacuous valid_or_eq
  Elaborated value is `fun P Q h1 h2 h => And.intro h1 h`; `mkAppN val xs` + `Core.betaReduce` drops `h2`; `exprUsesFVar` → false → `throwError "... leaves explicit propositional hypothesis(es) [_h2] unused ..."` → rc=1. Same for `valid_exists_eq` (`h2 : P 2` unused in `⟨h1, h⟩`). `#sr_check_idiomatic` passes both because `findUnusedExplicitPropHypsStrict` additionally checks `usedInSig`/`conclUsed` (`StyleAudit.lean:196-200`).
  Effect: `test_nonvacuous_idiomatic_and_witness_accept_valid_theorems` fails its `assertEqual(res.returncode, 0)` (`test_meta_audit.py:419`) → 2 of 7 methods red → 101/103, directly contradicting receipt §3 row 58 (`103/103 OK`, "0 skipped") and `GDM_FORMAL_PAPERS_PR_DRAFT.md:80` (`103/103 tests pass in all three modes`). CI stays green only because the `metadata` job has no `lean` (test skips) and the `build` job never runs `unittest`.
  Minimal fix (either): (a) make the hypothesis genuinely used in the term, e.g. `: Q ∧ P ∧ (Or.inl h1 = Or.inr h2) := ⟨h2, h1, h⟩` (and `: P 2 ∧ P 1 ∧ ((⟨1,h1⟩ : Exists P) = ⟨2,h2⟩) := ⟨h2, h1, h⟩`); or (b) make the second binder implicit `{h2 : Q}` / `{h2 : P 2}` (the gate only inspects explicit binders, `VacuityAudit.lean:315`). Re-run the 3-mode matrix before restating the count.
  Note: `PaperLib/Meta/Compat.lean` is not in the snapshot; the conclusion rests on `exprUsesFVar` being pure (it is used without `←`/`liftM`), which precludes type traversal.

P2

[P2-1] Receipt cites a non-existent line range for `peelSpecBinders`
  Where: `staged/GDM_FORMAL_PR_R2_CLOSURE_RECEIPT.md:29` — "(`VacuityAudit.lean:212-230`)".
  Root cause: `repo_baseline/PaperLib/Meta/VacuityAudit.lean` is 145 lines, so 212-230 matches nothing in the baseline; in `repo_patched` lines 212-230 are the `Iff`/`Nat.le`/`And` arms of `isTriviallyAbsurdProp`. `isNegationArrow` is `:256-260`, `peelSpecBinders` is `:264-285`.
  Fix: cite `PaperLib/Meta/VacuityAudit.lean:256-285`.

[P2-2] Subcase count 52 is a mix of `subTest`s and bare assertions
  Where: `staged/GDM_FORMAL_PAPERS_PR_DRAFT.md:80`, `staged/GDM_FORMAL_PR_R2_CLOSURE_RECEIPT.md:44` — "`5` methods, `52` subcases".
  Root cause: `test_check_source_options.py` has exactly 48 `subTest` cases (17 at `:22-44`, 15 at `:52-83`, 16 at `:109-126`); the remaining 4 are plain assertions inside `test_rejects_registration_and_megatheorem_attributes_after_nested_brackets` (3, `:91-101`) and `test_rejects_existing_soundness_and_option_bypasses` (1, `:106`). Method counts (5/7/18) and the 100 gate-invocation total are correct.
  Fix: restate as "5 methods, 48 subcases (+4 single assertions)" or "52 cases".

[P2-3] Remaining coverage gap: `register_*` homes are outside the forbidden-token set (not a guillemet bypass)
  Where: `repo_patched/scripts/check_source_options.py:49-67` (`FORBIDDEN_TOKENS`, `TOKEN_PATTERN`, `CANDIDATE_WORDS`).
  Root cause: `register_option`, `register_builtin_option`, `register_simp_attr`, `register_simp_extension` are not keywords/fragments at all, so a content module importing only `Mathlib` can register options/attributes uncaught — escaped or not. R2's guillemet work neither closes nor regresses this.
  Fix (if in scope): add `"register_option", "register_builtin_option", "register_simp_attr"` to `FORBIDDEN_TOKENS` (they flow into `CANDIDATE_FRAGMENTS` automatically) plus 2 negative tests.

Verification checklist

P1-1 PASS (impl) — `isNegationArrow` (`VacuityAudit.lean:256-260`) guards both the direct `.forallE` arm (`:271`) and the `whnfD` arm (`:281`); loose-BVar test defers pruning for `(x : A) → P x → False` until the body is `False`; `let`/mdata handled by `consumeMData`+`whnfD`; direct and `MyFalse`-aliased arrows both stop. Caveat: a conclusion of `… → False` stops peeling at the top binder, so `(h : 1 = 2) : False` is not flagged — correct, that type is literally `1 ≠ 2`. Regression test itself is the P1 above.
P1-2 PASS — `_unmask_guillemets`/`_iter_attribute_top_level_spans`/`_iter_attr_token_matches` traced against all 15 guillemet negatives and 16 benign positives; `@[simp [«x]y»], «implemented_by» bar]`, `import «Mathlib».«Lean».Expr`, `«debug».«skipKernelTC»`, `«maxHeartbeats» 0`, `Foo.«extern»`, `«Foo».«extern»`, `«my implemented_by»` all behave as claimed. No residual bypass found: `CANDIDATE_FRAGMENTS` is substring-closed (`check_source_options.py:73-75`), and comment/string adjacency is neutralized because `_DIRECT_COMPILER_IMPORT_RE` and all attribute scans run on blanked text (`:290-334`). Escaped `set_option`/`register_*`: `set_option` is a keyword (not escapable); `register_*` gap = P2-3.
P1-3 PASS — `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md:24-29` cites `journals/toc-v021a010/README.md` lines 27–28 and `Papers/toc_v021a010/`; zero `toc-v021a009` anywhere in the three publishable files (only the receipt's closure row names the removed id).
P2-1 PASS — `!(← isProp (← inferType lhsW))` at `VacuityAudit.lean:171` wraps both the distinct-constructor `return` and the field-recursion loop; all fvars in reach are telescope-scoped, so `inferType` is safe; `Or`/`Exists` (Prop) blocked, `Int`/`Option`/`Nat.succ` field recursion retained.
P2-2 PASS — dot rejection `:230`, `span_start = i + 1` on depth-1 `[` `:196`, `depth >= 1` flush `:206`; `x.attribute [0]` and unclosed `@[simp [foo, implemented_by bar` both behave.
P2-3 PASS — five closures present (`canonicalCoreWitness?` `:131-145`, `Fin 0` `:196`, And recursion `:112-117`, Iff `:211-216`, Prop-Eq `:204-210`) and the positive guard holds because `Empty` is absent from `canonicalCoreWitness?` and `isTriviallyTrueProp Empty` is false.
P2-4 PASS — `lean_action_ci.yml:84` runs `pre_commit.py --diff-base HEAD^1 --fast`, and the workflow never invokes `kernel-check`; `KernelCheck.lean` runs only under `if not fast` (`pre_commit.py:1324` → `:1069-1084`).
P2-5 PASS — `PR_DRAFT.md:12-87` preserves all 4 Summary bullets, all 5 Licensing items with Google CLA `[ ]` unchecked (`:62`), all 6 Verification items plus the axioms sub-bullet, and `## Formalization Notes / Caveats`; annotations are all conservative (CI-deferred/N-A), not overstated.
P2-6 PASS — `_LAKEFILE_LEAN_OPTS` (`test_meta_audit.py:21-35`) is a 13/13 name-and-value match for `lakefile.toml:8-20` (incl. `autoImplicit`, `warningAsError`, all six `weak.linter.*`).
P2-7 PASS — `_extract_error_blocks` (`:39-53`) splits on `error|warning|info` headers, drops warning/info blocks, folds continuation lines, and has a dedicated unit test (`:133-148`) covering mid-block and post-warning cases.
P2-8 FAIL — method counts correct (5 / 7 / 18) and 100 gate invocations reproduce (3 isolated + 9 + 8 + 48 + 2 + 30 = 100; 97 core + 3), but the receipt's `peelSpecBinders` line range is wrong (P2-1) and "52 subcases" is 48 (P2-2).
P2-9 PASS — `doctor.py:21-22` is exactly the `curl … | python3 - check --arxiv 2407.14091` quickstart; `AGENTS.md:10` is the `**PaperLib**` stack item containing "no umbrella `.lean` files"; the only `.jsonl` enforcement is orphan-on-deletion (`pre_commit.py:88-91`), so §2's rewrite is accurate.
P2-10 PASS — `<= 100` cols on every line that approaches the limit (max observed 99: `Audit.lean:76-78`, `VacuityAudit.lean:369`, `VacuityAudit.lean:188` = 96); both previously long lines are wrapped (`StyleAudit.lean:86-87` = 93).
P2-11 PASS — `Audit.lean:74-81` contract docstring matches the code exactly (`levelParams.length` `:92`, `.default` `isDefEq` `:110`, `value?`-gated Prop body `:98-109`, non-Prop → `rawSpecType` `:108-109`); `PR_DRAFT.md:85-87` restates it without overreach; `spec_ho`/`spec_let`/`opaque` tests present (`test_meta_audit.py:206-211`, `:247-252`, `:203-205`); zero local paths, internal IDs, secrets, or `Co-Authored-By:` trailers in `formal-papers-verifier.patch`, `GDM_FORMAL_PAPERS_PR_DRAFT.md`, `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` (the `$HOME/Projects/expedition/...` paths and `AUDIT_GDM_FORMAL_PR_R1_DEC05.md` occur only in the receipt, which §2/§5 scope as internal). Patch/§ line-count boilerplate checks out: 1280 lines / 59,178 B, 87 / 12,676 B, 38 / 4,801 B.

session_id: local-6b9b74ed8261644553879fe2b13cbb1e3682702f4ec0446e12ea1b96651c6025
`````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `80.7s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Raw JSON Log SHA-256:** `078adbff71c7cfe74d609262cf0b450aa828851a6be55f6a1e7672b723c23449` (`1,535` L, `313,938` B; `1` turn, `20` RO `file_system.read_file` effects, `0` bash/write)
- **Extracted Critique SHA-256:** `40dbf0dbfe44c6346b1c479cd1ebf6e7e42c46594c84f27e09b417fff085e3a4` (`33` L, `4,422` B)
- **Raw Verdict:** `CLEAR_FOR_PI_SIGNOFF` (`P0: 0 | P1: 0 | P2: 1`) — *Note: Host live Lean `4.36.0` execution **refuted `vibe P2-1`** (`«opaque» def ...`, `by «native_decide»`, and `«set_option» ...` all fail elaboration with `rc=1` `unexpected identifier` / `unknown tactic`, because Lean 4 parses `«...»` strictly as identifier tokens, never as reserved keywords or tactic syntax atoms).*

`````markdown
All evidence gathered. The patch is clean of leaks/trailers, the Lean guards are in place, and counts reconcile. One residual adversarial gap found in the guillemet handling.

VERDICT: CLEAR_FOR_PI_SIGNOFF
COUNTS: P0=0 | P1=0 | P2=1

## P0
None.

## P1
None. All three blocking items verified closed in the patched sources (details in checklist below).

## P2
1. **Residual guillemet-escaped keyword bypass for `opaque` / `native_decide` (and bare `«set_option»` itself) in `check_source_options.py`.**
   - `file:line`: `repo_patched/scripts/check_source_options.py:107-113` (`_SOUNDNESS_BYPASS_RE` runs on blanked `b`, where `strip_comments_and_strings` has blanked `«...»` interiors per `lean_source.py:158-165`), and `:115-118` (`_SOUNDNESS_GUILLEMET_BYPASS_RE` covers only `«skipKernelTC»`, `«ofReduceBool»`, `«trustCompiler»`, `«maxHeartbeats» 0` — not `«opaque»`/`«native_decide»`); `TOKEN_PATTERN` likewise runs on `code` (`:250-266`) with guillemet interiors still blanked.
   - Root cause: guillemet interiors are unmasked only for attribute-token and the four option regexes, never for declaration keywords / tactic names.
   - Counterexample: `«opaque» def x : Nat := 0` or `theorem t : 1 = 1 := by «native_decide»` in a `PaperLib` content file returns `{}` from `forbidden_tokens(..., check_headers=True)` (Lean 4 parses guillemet-quoted keywords as keywords).
   - Minimal fix: add `«(?:opaque|native_decide)»` to `_SOUNDNESS_GUILLEMET_BYPASS_RE` (run on `ub`), and match `«set_option»` in `TOKEN_PATTERN` via the unmasked buffer.
   - Severity note: command-level gates (`verifyConstAxioms` rejects `.opaqueInfo`, `lake exe axioms` rejects `ofReduceBool`/`trustCompiler`/`sorryAx`) still backstop these, so this is static-pre-filter hardening, not a P1 regression.

## Verification checklist
- **P1-1 PASS** — `isNegationArrow` guards both the direct `.forallE` arm and the `whnfD` arm of `peelSpecBinders` (`VacuityAudit.lean:255-275`); `valid_neg_arrow`/`valid_neg_alias` positive tests present (`test_meta_audit.py:379-391`), vacuous cases still rejected.
- **P1-2 PASS** — `_unmask_guillemets`, `_iter_attr_token_matches`, `_SOUNDNESS_GUILLEMET_BYPASS_RE`, guillemet-aware `_DIRECT_COMPILER_IMPORT_RE` all present (`check_source_options.py:151-232`); 15 guillemet negative + 16 benign positive subcases in `test_check_source_options.py`. (Residual keyword gap logged as P2 above.)
- **P1-3 PASS** — `HYGIENE_ISSUE_DRAFT.md` §3 cites `journals/toc-v021a010/README.md` lines 27–28; zero `toc-v021a009` strings in the draft.
- **P2-1 PASS** — `!(← isProp (← inferType lhsW))` guards constructor block in `isAbsurdEq` (`VacuityAudit.lean:167`); `valid_or_eq`/`valid_exists_eq` tests present.
- **P2-2 PASS** — dot-preceded rejection (`check_source_options.py:226-227`) and `depth >= 1` tail flush (`:194-195`); positive/negative tests present.
- **P2-3 PASS** — all five bounded closures + `valid_empty_forall_hyp` guard present in `VacuityAudit.lean` and `test_meta_audit.py`.
- **P2-4 PASS** — PR draft correctly states CI runs `pre_commit.py --fast` without `kernel-check` (`PR_DRAFT.md` item 3 note).
- **P2-5 PASS** — PR draft preserves all template sections; Google CLA item remains `[ ]` unchecked, matching `pull_request_template.md:16`.
- **P2-6 PASS** — `_LAKEFILE_LEAN_OPTS` (`test_meta_audit.py:24-37`) matches exactly the 13 `[leanOptions]` at `lakefile.toml:7-20`; `_extract_error_blocks` + dedicated test present.
- **P2-8 PASS** — counts reconcile: `test_check_source_options.py` 5 methods / 52 subcases (17+15+3+1+16); `test_meta_audit.py` 7 methods; new `test_pre_commit.py` method at line 1153.
- **P2-9 PASS** — §1 cites `scripts/doctor.py:22` (runnable curl quickstart, confirmed); §2 leads with `AGENTS.md:10` umbrella rule and orphan-only `.jsonl` check.
- **P2-10 PASS** — all non-import lines in the three patched `.lean` files are ≤100 cols (eyeball-verified full reads).
- **P2-11 PASS** — `#sr_verify_against` contract docstring (`Audit.lean:81-89`), `Formalization Notes / Caveats` in PR draft, `spec_ho`/`spec_let`/`opaque` tests present; all 3 publishable files free of local paths, internal IDs, secrets, and `Co-Authored-By:` trailers (full 1280-line patch read). Note: the internal closure receipt (not publishable) does contain `$HOME/Projects/...` paths — acceptable since it stays out of the PR artifacts.
`````
