# Upstream PR / Issue Leads: `google-deepmind/formal-papers` & `GAIR-NLP/daVinci-prover`

> **Status:** Local read-only triage (`$0.00` spend, `0` pushes, `0` external PRs/issues opened, `UPSTREAM_PR_QUEUE.md` untouched).
> **Anchor Repos:** `google-deepmind/formal-papers` (`Apache-2.0`, `main @ 642cfe616f`, tag `v4.36.0 @ 73c76b4ba5`, Lean `v4.36.0`) and `GAIR-NLP/daVinci-prover` (`MIT`, `pushedAt: 2026-11-13T05:33:38Z`, Lean `4.35.0`) + Hugging Face `davinci-prover/*`.

---

## A. `google-deepmind/formal-papers` & Sharded `formal-papers-<period>` Leads

### Lead 1 (`SOP-23` / Soundness): Parameterized `Prop` Predicate Bypass in `#sr_verify_against` (`PaperLib/Meta/Audit.lean`)
- **Finding:** Unparameterized `Prop` specs (`def spec_prop : Prop := 1 = 2` vs. `def proof_prop : Prop := True`) are rejected fail-closed by `#sr_verify_against` in Lean `4.36.0` (`rc=1`, `[PaperLib Gate] Type mismatch between proof_prop (Prop) and frozen statement spec_prop (1 = 2)`). However, `rawSpecType.consumeMData.isProp` evaluates to `false` for parameterized `Prop` functions (`Nat -> Prop`), so `def spec_param (n : Nat) : Prop := n = n + 1` vs. `def proof_param (_n : Nat) : Prop := True` passes `#sr_verify_against proof_param spec_param` cleanly (`rc=0`) in live Lean `4.36.0` verification.
- **Proposed Minimal Fix:** Unwrap `forall` telescopes (`Meta.forallTelescopeReducing`) to inspect whether the result sort is `Prop`, and compare unfolded/definitional signatures when comparing `Prop`-returning definitions (`def` predicates) rather than stopping at type equality of `Nat -> Prop`.

### Lead 2 (`SOP-23` / Anti-Vacuity): Syntactic-Only Checks in `#sr_check_nonvacuous` & `StyleAudit` (`PaperLib/Meta/{VacuityAudit,StyleAudit,Linter/UnusedPropHyp}.lean`)
- **Finding:** Live Lean `4.36.0` reproduction confirms:
  - `theorem vac_false (_h : False) : 3 = 4 := False.elim _h` is rejected (`rc=1`, `[PaperLib Non-Vacuity Gate] vac_false assumes False directly`),
  - `theorem vac_arith (_h : 1 = 2) : 3 = 4 := by contradiction` passes (`rc=0`),
  - `def MyEq (x : Nat) : Prop := x = x` with `theorem my_eq_thm (n : Nat) : MyEq n := rfl` passes (`rc=0`), because syntactic checks (`isSyntacticEqSelf` / `isSyntacticExcludedMiddle`) do not call `whnf` / `whnfD` first, and vacuity checks only reject literal `False` / syntactic `a != a` hypotheses.
  - Similarly, `UnusedPropHyp.lean` checks explicit `Prop` binders while missing implicit/typeclass vacuous hypotheses.
- **Proposed Minimal Fix:** Apply bounded `whnfD` before syntactic vacuity/tautology pattern matching, detect trivially absurd constructor equations (`Nat.zero = Nat.succ _` / literal inequalities) in hypothesis telescopes, and expand `UnusedPropHyp` binder inspection beyond explicit `Prop` binders.

### Lead 3 (`SOP-23` / Static Regex): Multi-Attribute & `attribute [...]` Bypass in `scripts/check_source_options.py`
- **Finding:** Live reproduction with `check_source_options.forbidden_tokens(..., check_headers=True, in_papers=False)` on `module`-prefixed snippets returns `{}` (no hit) for:
  - `@[inline, implemented_by foo] def bar : Nat := 0`,
  - `attribute [implemented_by foo] bar`,
  - `@[inline, extern "c_foo"] def bar : Nat := 0`,
  whereas `set_option debug.skipKernelTC true in theorem t : True := trivial` is flagged (`{2: {'set_option', 'skipKernelTC'}}`). Although `KernelCheck.lean` catches compiled `.olean` IR overrides later, the static source filter misses non-first attributes and standalone `attribute [...]` declarations.
- **Proposed Minimal Fix:** Parse attribute brackets token-wise after comment/string stripping so `implemented_by`, `extern`, and other soundness-bypass attributes are flagged regardless of position inside `@[...]` or `attribute [...]`.

### Lead 4 (Defense-in-Depth Verification): Independent `leanchecker --fresh` Missing from CI (`lean_action_ci.yml` & Period Repos)
- **Finding:** `Axioms.lean` loads environments via `importModules ... (trustLevel := 1024)`, neither `.github/workflows/lean_action_ci.yml` nor `scripts/pre_commit.py` runs `leanchecker --fresh` (or an independent kernel like `nanoda`), and checked `formal-papers-<period>` repos (`2024`, `2025`, `2026`) lack `.github/workflows` CI configs (HTTP 404).
- **Proposed Minimal Fix:** Add a `leanchecker --fresh` replay step on changed targets in hub CI and a lightweight validation workflow in period repos.

### Lead 5 (Cross-Platform Hygiene, Related `google-deepmind/formal-papers#1`): 30 Case-Insensitive Path Collisions in `PaperLib/`
- **Finding:** Hub `main @ 642cfe616f` contains `30` case-insensitive path collisions (`15` `.lean` + `15` `.jsonl` pairs, e.g., `NAry`/`Nary`, `FTRL`/`Ftrl`, `BorellTIS`/`BorellTis`), corroborating open issue `formal-papers#1` (macOS APFS checkout failures).
- **Proposed Minimal Fix:** Add a case-folded path uniqueness check to `scripts/pre_commit.py` and normalize the `15` colliding module pairs.

### Lead 6 (Metadata & Docs Drift): Missing `.jsonl` Annotation & Broken Example Target
- **Finding:** Hub contains `84,004` non-Meta `.lean` files vs. `84,003` `.jsonl` annotations (`PaperLib/Combinatorics/BoundedExpansion.lean`, an umbrella re-export module, has no `.jsonl`), `README.md`, `CONTRIBUTING.md`, and `scripts/doctor.py` reference `formal-papers-2024/arxiv/2407.14091` (absent from `4,238` 2024 arXiv directories; HTTP 404), and `formal-papers-2025/journals/toc-v021a009/README.md` references an absent `Papers/toc-v021a009.lean`.
- **Proposed Minimal Fix:** Update quickstart examples to an active verified entry and enforce exact 1-to-1 `.lean`/`.jsonl` parity (or an explicit umbrella exception) in `pre_commit.py`.

---

## B. `GAIR-NLP/daVinci-prover` & Hugging Face `davinci-prover/*` Leads

### Lead 7 (Kernel Replay Default): `"enable_nanoda": False` in `src/dvp/verification/comparator.py:241`
- **Finding:** Even though `daVinci-prover` has strong process sandboxing (`lean_isolation.py` Landlock+seccomp, `native_comparator_sandbox.py`, fixed-env `CommandParserWorker.lean`, and evidence-origin firewalls in `verifier_evidence.py`), its comparator config sets `"enable_nanoda": False` by default (`comparator.py:241`), disabling second-kernel replay unless overridden.
- **Proposed Minimal Fix:** Expose `--enable-nanoda` cleanly in CLI configs and document/enable dual-kernel verification for final benchmark evaluations.

### Lead 8 (Paper-to-Code Parity): Memory Compaction Disabled in OSS v2 (`docs/usage.md:191`)
- **Finding:** In `arXiv:2611.16433v1` (Tables 6 & 11), deterministic rule-based compaction at the 200K-token threshold drives `+25.7 pp` pass@1 on FATE-H (`16.3 -> 42.0` on Qwen3.5-35B), whereas the public `GAIR-NLP/daVinci-prover` v2 release explicitly disables compaction (`docs/usage.md:191`).
- **Proposed Minimal Fix:** Re-expose the deterministic compaction switch behind an explicit CLI flag in `dvp prove` / `dvp eval` for faithful reproduction of Table 6/11.

### Lead 9 (Dataset Provenance & Licensing): Missing SPDX Licenses & Unfiltered Failed Verification Rows in `davinci-prover/*`
- **Finding:** Across all four public Hugging Face datasets (`agentic-prover-midtrain`, `agentic-prover-SFT`, `agentic-prover-RL`, `agentic-prover-RL-env`), both HF tag and dataset-card SPDX license metadata are absent (`tags_lic=[]`, `card_lic=None`). Furthermore, in `davinci-prover/agentic-prover-midtrain`, only `1,785,138 / 4,662,378` (`38.29%`) of `decompose-4.35-verified` and `328,534 / 1,027,263` (`31.98%`) of `revision-4.35-verified` pass Lean `4.35` checks (`61.71%` and `68.02%` failed/unverified).
- **Proposed Minimal Fix:** Add explicit dataset card license headers (matching upstream MIT/Apache-2.0/CC-BY derivations) and split/document verified-only vs. raw negative-trace subsets in the README/configs so downstream trainers do not ingest `>60%` unverified proofs unintentionally.
