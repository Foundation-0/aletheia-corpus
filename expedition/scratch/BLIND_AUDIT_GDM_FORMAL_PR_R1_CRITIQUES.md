# Blinded External Panel Critiques — `google-deepmind/formal-papers` Pre-Submit Gate (`R1`)

- **Audit ID:** `AUDIT-GDM-FORMAL-PR-R1`
- **Date (UTC):** `2026-12-05T22:02Z`
- **Directive:** `council-gdm-pr` (`#6897`, `SOP-11` / `SOP-23` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` external push/submit)
- **Blinded Prompt:** `PROMPT_BLIND.md` (`66` L, `8,114` B, `sha256:776d3a2b09605a44055a0d424c29175d50e3ac7c5496d7122e6911fc5274072b`, zero reviewer model/vendor/tier/CLI mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/gdm_pr_audit/r1/snap/` (`chmod -R a-w`, `formal-papers-verifier.patch @ c3f1bb08`, `GDM_FORMAL_PAPERS_PR_DRAFT.md @ bebacb0b`, `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md @ d55568a8`, `GDM_FORMAL_PR_STAGE_RECEIPT.md @ 6bdcf1bf`, `repo_baseline/` & `repo_patched/` at `main @ 642cfe616f`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `447.3s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --prompt .../PROMPT_BLIND.md --log .../hermes.log --cwd .../snap --timeout 420`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log SHA-256:** `4246ba6ae03d3ab11f24ddee399fc8279edb3d775c14e50fb89301b2486e842a` (`177` L, `13,381` B)
- **Raw Verdict:** `FIX_REQUIRED` (`P0: 1 | P1: 2 | P2: 13`) — *Note: Host execution refuted `P0-1` (`pos_pred_b_witness_nonvacuous`, `Nat.le` does not reduce to `True` under `whnfD`; `101/101 OK`, `6/6 OK` across 3 Python modes) and `P2-7` (`@[init foo]` IS caught), while confirming `P1-2` (`→ False` regression) and `P1-3` (`@[«implemented_by»]` Lean `4.36.0` live bypass)!*

`````markdown
VERDICT: FIX_REQUIRED
COUNTS: P0=1 | P1=2 | P2=13

P0

1) New regression test asserts a diagnostic the gate can never emit → suite red, contradicting "101/101" and "6/6".
   Files: repo_patched/scripts/test_meta_audit.py:265,273 (staged/formal-papers-verifier.patch:848,856);
          repo_patched/PaperLib/Meta/VacuityAudit.lean:97-110 (isTautologicalConclusion?),
          :233-236 (conclusion checked before hypotheses).
   Why it fails: `#sr_witness pos_pred_b : (1 = 2) → PosPred 0` has type `(1=2) → PosPred 0`.
   peelSpecBinders pops the arrow, leaving conclusion `PosPred 0`. `PosPred n := 0 < n + 1`, so at 0:
   `0 < 0+1 ↝ Nat.lt 0 1 ↝ Nat.le 1 1 ↝ True` under `whnfD` (.default). isTautologicalConclusion? therefore
   throws "has trivial conclusion `True`." — before the hypothesis loop runs. The test requires
   ("pos_pred_b_witness_nonvacuous", "contradictory hypothesis"), which never appears on the error line;
   `_assert_each_error` (:87-99) requires the needle on the same line as `error:`, so `assertTrue` fails.
   Fix: change the case to a non-trivial conclusion, e.g.
   `#sr_witness pos_pred_b : (1 = 2) → 3 = 4 := by intro h; contradiction`, and re-state PR/receipt test
   totals from an actual run.

P1

2) False positive on legitimate negation theorems written with an explicit arrow (`P → False`) — a new
   regression vs baseline.
   Files: repo_patched/PaperLib/Meta/VacuityAudit.lean:215-218 (unconditional peel of any syntactic `.forallE`)
          vs :224-226 (the `_ → False` stop exists only in the def-unfolded branch); check at :244-245.
   Baseline behaviour: repo_baseline/PaperLib/Meta/VacuityAudit.lean:98-115 only rejected literal `False`
   hypotheses and syntactic `Ne`/`Not`, so the arrow form passed.
   Minimal reproducer:
     theorem t (n : Nat) : (0 = n + 1) → False := fun h => Nat.ne_of_lt (Nat.lt_succ_self n) h.symm
     #sr_check_nonvacuous t        -- now rc=1 "assumes trivially contradictory hypothesis `0 = n + 1`"
     theorem t2 : (1 = 2) → False := fun h => Nat.noConfusion h
     #sr_check_nonvacuous t2       -- now rc=1, while `theorem t3 : 1 ≠ 2` passes
   Both are genuine theorems; `¬ (0 = n+1)` passes but `(0 = n+1) → False` is rejected. The PR text
   (staged/GDM_FORMAL_PAPERS_PR_DRAFT.md:42) only promises the *def-unfolded* arrow is stopped, so the
   prose is technically narrow, but the behavioural asymmetry is real and untested.
   Fix: in the syntactic `.forallE` branch, mirror the guard: if `!b.hasLooseBVars 0 && b.isConstOf False`
   then stop (return `k xs e0`) instead of binding the premise. Add both surface forms to the tests.

3) Guillemet-quoted attribute names bypass the soundness attribute scan entirely.
   Files: repo_patched/scripts/check_source_options.py:247-254 (scan runs over `_blank()`);
          repo_baseline/scripts/lean_source.py:120-129 (guillemet *interior* is blanked, quotes kept).
   Reproducer:
     forbidden_tokens("module\n@[«implemented_by» foo] def bar : Nat := 0\n", check_headers=True)
     -> {}          # and `attribute [«extern» "c_foo"] bar` -> {}
   Lean treats `«implemented_by»` as the identifier `implemented_by`, so the attribute applies, yet the
   scanner sees `@[«              » foo]`. Baseline had the same masking hole, but this gate is now the
   only static defence for these attributes and CI does not run kernel-check (see P2-5). The new test list
   (repo_patched/scripts/test_check_source_options.py:23-43) has no guillemet case.
   Fix: scan attribute spans on text where guillemet quotes are unblanked (or strip `«`/`»` before matching),
   and add `«implemented_by»`/`«extern»`/`«csimp»` cases.

P2

4) Remaining detector gaps (VacuityAudit). repo_patched/PaperLib/Meta/VacuityAudit.lean:164-206 handles only
   `False/Empty/PEmpty`, `Ne`-self, `¬`-of-tautology, `Eq`, `Nat.le`, `And`, `Or`, `Exists`. Still passing rc=0:
     theorem a (h : ∀ x : Nat, False) : 3 = 4 := h 0 |>.elim        -- Pi hypothesis
     theorem b (h : ∀ x : Nat, 1 = 2) : 3 = 4 := absurd (h 0) (by decide)
     theorem c (h : False ↔ True) : 3 = 4 := absurd h.mpr True.intro
     theorem d : (1 = 1) ∧ True := ⟨rfl, trivial⟩                    -- conclusion not checked for And/True
     theorem e (h : True = False) : 3 = 4                            -- Prop-level, not Bool ctors
     theorem f (x : Fin 0) : 3 = 4 := x.elim0                        -- empty type not recognised
   Fix: recurse into Pi hypotheses (`∀ x, absurd body`), add `Iff`/`True = False`/`Fin 0`/`Empty`-like
   empties, and extend the tautology check to `And`-of-`True`/eq-self. Add cases to test_meta_audit.

5) `isAbsurdEq` ignores proof irrelevance for Prop-valued inductives.
   repo_patched/PaperLib/Meta/VacuityAudit.lean:142-157: distinct constructors of the same inductive are
   declared absurd. For `Or`, both constructors inhabit the same `Prop`, so
     theorem t (P Q : Prop) (h1 : P) (h2 : Q) (h : Or.inl h1 = Or.inr h2) : 3 = 4 := ...
   is satisfiable (indeed the hypothesis is provable by `Subsingleton.elim`), yet the gate calls it
   "trivially contradictory". Contrived but unsound; guard the distinct-constructor rule with
   `!(← isProp lhsType)` (and skip `Or`-like Props).

6) `check_source_options` attribute-span edge cases.
   repo_patched/scripts/check_source_options.py:147-180, :252-253:
   a. False positive on qualified names: `@[inherit_doc Foo.extern]` yields `{line: {"extern"}}` because
      `inside_identifier` only rejects tokens *inside* an identifier; trailing `.extern` is a separate token.
   b. Truncation: an unclosed nested `[` leaves `depth > 1`, so the tail after it is never scanned
      (the `depth == 1` final yield at :179 does not fire).
   Fix: require the matched token to be a standalone attribute name (preceding non-space char in `[,` or
   span start), and flush a final span for any `depth >= 1`.

7) Registration prefilter still drops `init`.
   repo_patched/scripts/check_source_options.py:56-59 lists `init`, but :69-75 builds `CANDIDATE_FRAGMENTS`
   and drops `init` (substring of `initialize`); :202 gates the registration scan on `has_candidate`, so
   `@[init foo] def bar : Nat := 0` → `{}`. Pre-existing, but it is exactly the class of miss this PR claims
   to close. Fix: add an explicit `init` opener check or keep `init` as a fragment.

8) `PaperLib/Meta/**` now gets no static source-option check in `--fast`/CI, and the reassurance in the PR
   draft does not hold there.
   repo_patched/scripts/pre_commit.py:1252-1262 filters Meta out; `.github/workflows/lean_action_ci.yml:84`
   runs `pre_commit.py --fast` (which skips `_run_lean_verification`, pre_commit.py:1324) and :106-115 runs
   only `module-system`/`axioms` — not `kernel-check`. So an `@[implemented_by]` added under
   `PaperLib/Meta/` is not caught in CI, contrary to staged/GDM_FORMAL_PAPERS_PR_DRAFT.md:52
   ("`KernelCheck.lean` already catches `.olean` overrides downstream"). Fix either wording or wiring
   (`lake exe kernel-check` in CI), or keep a narrow Meta scan for the soundness attributes only.

9) Issue draft mis-attributes the "1-to-1 invariant" to scripts that do not enforce it.
   staged/GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md:20-22 says adding the jsonl or documenting it in
   `scripts/check_annotations.py` and `scripts/pre_commit.py` "would make the 1-to-1 invariant exact".
   `check_annotations.py:206-236` only validates annotations that exist (it checks that referenced modules
   exist, never that every module has a jsonl); `pre_commit.py:88-91` only flags an *orphan* jsonl when a
   module is deleted, and :739-745 only adds *existing* companions. Nothing fails today for
   `BoundedExpansion`. Fix: state it as a documented convention (AGENTS.md) and, if desired, propose adding
   a missing-companion check as new work.

10) Issue draft omits that `PaperLib/Combinatorics/BoundedExpansion.lean` violates the repo's own "no
    umbrella `.lean` files" rule (AGENTS.md §1 item 2, §2). The draft's first remedy (add
    `annotations/.../BoundedExpansion.jsonl`) legitimises a file the guidelines say should not exist.
    Recommend leading with "delete or split the umbrella, or add an explicit umbrella exemption".

11) Issue draft over-cites `scripts/doctor.py`.
    staged/GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md:14 lists doctor.py "lines 22, 210-211, 1116" as
    quickstart uses. Line 22 is the docstring quickstart (correct); :210-211 is a `ValueError` example
    string ("Expected e.g. '2407.14091'") and :1116 is argparse help text — neither is a command a user
    runs or that a sparse-checkout depends on. Narrow the claim to :22 (and README/CONTRIBUTING commands).

12) PR checklist does not follow the template for `PaperLib/` PRs.
    staged/GDM_FORMAL_PAPERS_PR_DRAFT.md:65-73 replaces `.github/pull_request_template.md:24-30`, whose
    line 29 requires `scripts/pre_commit.py`, `scripts/check_annotations.py`, and
    `scripts/reverse_cone_ci.py` to pass for `PaperLib/` PRs; the draft only cites `pre_commit.py --fast`
    and omits `reverse_cone_ci.py`, `check_annotations.py`, `lake exe runLinter`, and `lake exe axioms`
    evidence. All boxes are `[x]` nonetheless. (CLA box correctly left `[ ]`; licensing/`.source/` boxes are
    supported.)

13) Test-scope count "62 Lean adversarial and positive subcases" does not reconcile.
    staged/GDM_FORMAL_PAPERS_PR_DRAFT.md:70 and staged/GDM_FORMAL_PR_STAGE_RECEIPT.md:50. From
    repo_patched/scripts/test_meta_audit.py: 3 isolation + 6 verify-reject pairs + 6 verify-accept specs +
    19×2 gate pairs + 2 witness + 10 accept = 65 asserted `(decl, needle)` pairs, or 74 `#sr_*` invocations;
    neither is 62. The "4/4, 29 subcases" figure for check_source_options is correct (16+3+1+9 = 29).

14) `test_meta_audit` does not mirror the lakefile options for the adversarial snippets.
    repo_patched/scripts/test_meta_audit.py:74-85 invokes `lean <file>` with no `-D` flags; only the meta
    module compile (:37-58) applies `autoImplicit=false`, `warningAsError=true`, etc. So snippets that would
    be rejected by repo policy (implicit free identifiers, warnings) still compile in the tests. Fix: pass
    the same `-D` set in `_run_lean`.

15) Receipt contains internal path/tracking tokens and must stay unpublished.
    staged/GDM_FORMAL_PR_STAGE_RECEIPT.md:14 (`$HOME/Projects/expedition/scratch/upstream_prs_gdm/`), :19
    ("apros"), :57 (`UPSTREAM_PR_QUEUE.md`, `cartography/`, queue row counts). The three publishable
    artifacts (PR draft, issue draft, patch) are clean of host paths, secrets, AI `Co-Authored-By:` trailers,
    and internal IDs — verified line by line.

16) `#sr_verify_against` statement-lock fidelity is binder-info/universe-count insensitive (no false
    positive found, but untested).
    repo_patched/PaperLib/Meta/Audit.lean:92-103: `isDefEq` does not distinguish `{n}` from `(n)`, and :85
    requires equal `levelParams.length`, so spec `theorem s {n : Nat} : n = n` and proof
    `theorem p (n : Nat) : n = n` compare equal while a proof with one extra unused universe parameter is
    rejected. Add both to the accept/reject matrix and document the intended surface-equality contract.
    (Also note: the spec is never axiom-checked, so `opaque` spec bodies are trusted by construction — value
    semantics are fine, but say so in the docstring.)

Per-area verification

  Area                                                        Result
  ----------------------------------------------------------  --------
  #sr_verify_against nullary/param/alias/dependent/poly/
    theorem specs, bodyless axioms, theorem-vs-theorem        PASS (no bypass or FP found)
  #sr_verify_against edge semantics (binder info, universes)  CONCERN (P2-16)
  #sr_check_nonvacuous / #sr_check_idiomatic signatures       FAIL (P0-1 test; P1-2 false positive)
  Detector completeness (∀/Iff/And-tautology/Fin 0)           CONCERN (P2-4, P2-5)
  #sr_witness                                                 FAIL (P0-1)
  check_source_options attribute scanning                      FAIL (P1-3 guillemet bypass)
  check_source_options false positives / spans                 CONCERN (P2-6, P2-7)
  pre_commit Meta parity                                      CONCERN (P2-8; parity claim overstated)
  New tests (check_source_options)                            PASS (29 subcases verified)
  New tests (meta_audit)                                      FAIL (P0-1; option mirroring P2-14)
  New tests (pre_commit)                                      PASS (structure/fixture sound; not runnable here)
  Patch applies / build                                       UNVERIFIED (read-only audit; no shell)
  Hygiene issue: local line refs (README/CONTRIBUTING/Axioms:324,
    leanchecker absence, 10-import umbrella)                  PASS
  Hygiene issue: enforcement/umbrella/doctor.py framing       CONCERN (P2-9/10/11)
  Hygiene issue: external 404/count claims (2407.14091, 84,004,
    toc-v021a009, 30 pairs)                                   UNVERIFIED in snapshot
  PR template & CONTRIBUTING/CLA policy                       CONCERN (P2-12; CLA correctly unchecked)
  Draft/receipt parity & leak hygiene (publishable three)     PASS (receipt P2-15)

session_id: local-afa2a0cb45103c2fd5d753aeb4bfe6cc31944469be27d406b91b35c29457721f
`````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `176.5s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt .../PROMPT_BLIND.md --log .../vibe.log --cwd .../snap --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Raw JSON Log SHA-256:** `9f7547864475d5699496aff13dc71ae350fd7b38bd3044ead65662476d57ea7d` (`1,827` L, `317,357` B; `1` turn, `25` RO `file_system.read_file` effects, `0` bash/write)
- **Extracted Critique SHA-256:** `f692468f054f20b1c5d739ce00037f6f972654d610bc0b87775ed0a0a2d07b9b` (`38` L, `5,716` B)
- **Raw Verdict:** `FIX_REQUIRED` (`P0: 0 | P1: 2 | P2: 6`) — *Note: Independently confirmed `P1-1` (`→ False` regression); `P1-2` (internal workspace identifiers) applies strictly to internal `GDM_FORMAL_PR_STAGE_RECEIPT.md` (unpublished), while all 3 publishable external artifacts have `0` leaks.*

`````markdown
I have enough evidence across all audit areas. Compiling the final verdict.

```
VERDICT: FIX_REQUIRED
COUNTS: P0=0 | P1=2 | P2=6
```

## Findings

**P1-1 — False positive in `peelSpecBinders` on explicit `→ False` arrows (defeq-identical to `¬`).**
`repo_patched/PaperLib/Meta/VacuityAudit.lean:212-232` (patch `staged/formal-papers-verifier.patch:196-216`): the direct `.forallE` match branch peels any arrow as a hypothesis, while the `Not`/`→ False` preservation only exists in the `isAppOf ``Not` guard and the `whnfD` re-match (`!b.hasLooseBVar 0 && ... isConstOf ``False`). Since `¬P` elaborates to `Not P` (const app, preserved as conclusion) but `P → False` elaborates to a raw `.forallE` (peeled as binder), the gate is inconsistent on definitionally identical types.
Reproducer: `theorem t (n : Nat) : (0 = n + 1) → False := fun h => by cases h` with `#sr_check_nonvacuous t` → rejected ("assumes trivially contradictory hypothesis `0 = n + 1`"), while `theorem t' (n : Nat) : ¬ (0 = n + 1)` is accepted (covered by `valid_not_zero_eq_succ` in `test_meta_audit.py`). The theorem is true and non-vacuous; rejection is a false positive. Fix: in the direct `.forallE` branch, apply the same `body.isConstOf ``False && !body.hasLooseBVar 0` test and keep such arrows as the conclusion.

**P1-2 — Internal tracking codes / workspace identifiers in a staged deliverable.**
`staged/GDM_FORMAL_PR_STAGE_RECEIPT.md:1,12,44,57-58`: contains the stage code `gdm-formal-pr-stage`, the workspace path `$HOME/Projects/expedition/scratch/upstream_prs_gdm/`, the internal tool invocation `aletheia audit-check --safety-scan --include-host-hygiene`, the queue file `cartography/UPSTREAM_PR_QUEUE.md` with a sha256, and the unexplained token `apros` (x2). The audit scope requires zero internal tracking codes across all drafts. No literal `<home-dir>/...` or `<users-dir>/...` path, no secrets, and no AI `Co-Authored-By:` trailers are present. Fix: strip/replace internal workspace, tool, and queue references before any external use.

**P2-1 — Remaining bounded-detector gaps in `isTriviallyAbsurdProp`** (`repo_patched/PaperLib/Meta/VacuityAudit.lean:160-198`): `False ↔ True` (`Iff`), `∀ x : Nat, 1 = 2`, `∀ x, False`, `Fin 0`/`BitVec` emptiness, and conjunct-trivial conclusions like `(x = x) ∧ True` are not detected. The detector is documented as bounded, so these are hardening gaps, not regressions. Fix: add `Iff` arms (both-absurd / both-trivial) and a `forallE` body check at low fuel.

**P2-2 — Span scanner misses attributes inside an unclosed nested bracket** (`repo_patched/scripts/check_source_options.py:147-181`, `_iter_attribute_top_level_spans`): `@[simp [foo, implemented_by bar]` (unclosed) leaves depth 2→1 with `implemented_by` inside the nested span, never yielded. Only affects syntactically invalid Lean (fails build anyway), so impact is nil; fix by yielding remaining depth>1 content as a best-effort span.

**P2-3 — `test_meta_audit.py` only mirrors the error-relevant subset of `lakefile.toml [leanOptions]`.** `staged/formal-papers-verifier.patch:524-543` passes `pp.unicode.fun`, `autoImplicit`, `relaxedAutoImplicit`, `maxSynthPendingDepth`, `warn.sorry`, `warningAsError` but omits `weak.linter.*` options (`repo_baseline/lakefile.toml:13-19`), so linter-as-error failures would not be reproduced by the new tests. Fix: add the `weak.linter.* -D` flags.

**P2-4 — `_assert_each_error` requires gate tag, decl name, and needle on one `error:` line** (`staged/formal-papers-verifier.patch:585-600`): wrapped multi-line Lean diagnostics would fail the test spuriously. Fix: match per-declaration across the joined error block instead of single lines.

**P2-5 — PR draft template parity.** `staged/GDM_FORMAL_PAPERS_PR_DRAFT.md` omits the template's "Source work (if applicable)" / "Main theorems" fields (`.github/pull_request_template.md:9-13`) and the PaperLib-PR checklist items `check_annotations.py` / `reverse_cone_ci.py` (template lines 29-30); title `close #sr_verify_against ...` reads like issue references (only `#1` exists). Not overclaiming (CLA box honestly left `[ ]`), but worth aligning wording/sections.

**P2-6 — Hygiene-issue external claims unverifiable from snapshot.** The `2407.14091` 404, `toc-v021a009` README drift, 30 collision pairs, and period-shard 404s in `staged/GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` are network claims; all locally checkable citations check out (`README.md:30,35,92`, `CONTRIBUTING.md:43,56,60-61,68-69,83`, `scripts/doctor.py:22-23,210-211,1116`, `scripts/Axioms.lean:324` `trustLevel := 1024`, `PaperLib/Combinatorics/BoundedExpansion.lean` 10-import umbrella, no `leanchecker --fresh` in `lean_action_ci.yml`).

## Per-area verification table

| Area | Verdict |
| :--- | :--- |
| `#sr_verify_against` soundness (Audit.lean) | PASS — telescope + `whnf` + `value?` handles nullary/parameterized/aliased/dependent/universe-poly specs; `axiom`/`opaque` specs rejected via `value? = none`; no bypass or false positive found |
| Vacuity/Style gates (`peelSpecBinders`, absurdity detectors) | CONCERN — P1-1 arrow-vs-`¬` false positive; bounded gaps P2-1 |
| `check_source_options.py` / `pre_commit.py` | PASS — masking covers raw strings/char literals/guillemets; nested-bracket depth tracking correct for valid code; Meta exclusion matches `_is_meta_infra`; P2-2 edge |
| New tests | CONCERN — temp-dir only, counts consistent (11 new = 4+6+1); P2-3/P2-4 hardening |
| Hygiene issue accuracy | PASS — all local citations verified; external claims flagged P2-6 |
| PR/policy/draft hygiene | CONCERN — P1-2 internal codes in receipt; P2-5 template parity; no secrets/host paths/Co-Authored-By |
`````
