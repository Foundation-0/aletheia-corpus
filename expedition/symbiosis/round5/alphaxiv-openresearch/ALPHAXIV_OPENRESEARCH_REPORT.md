# AUDIT-057: Bidirectional Tomography of `alphaxiv/OpenResearch` & Sibling Harness/Verifier Repos (`R5-P02`)

> **Wave / Round:** Wave 2 — Round 5, Arm R5-2 (`AUDIT-057`, Portal `R5-P02`)  
> **Owner:** `peer-weaver`  
> **Oracle Class & Honest Novelty Tag:** `exact+anchor` | **`N1`** (clean-room zero-float formal invariants + live-reproduced upstream security/verifier defect tomography & hardened stdlib gates; zero inflated `N2` claims)  
> **Ethics & Read-Only Covenant:** **100% READ-ONLY** on all five `github.com/alphaxiv/*` repositories (`0` external PRs, issues, comments, or local working-tree modifications; `git status --porcelain` verified clean across all `5/5` shallow clones).

---

## 1. Pinned Read-Only Target Inventory (`5` `alphaxiv/*` Repositories)

All findings below are anchored to exact immutable commit SHAs inspected locally under `symbiosis/round5/repos/` (`aletheia v1.3.0 audit-check` census performed read-only):

| Repository (`github.com/alphaxiv/...`) | Lang / Stars | Pinned Commit SHA | Files (`.py` / `.json`) | `aletheia v1.3.0` Automated Census |
|---|---:|---|---:|---|
| `OpenResearch` | Rust (`8,385★`) | `48f42c450ca00ab08fe10358989311193b0f81c6` | `1,245` (`55` / `60`) | `0` CRLF, `0` leaks, `221` bare asserts (vendored `demo/nanochat/`), **`11` duplicate JSON keys** (`ui/messages/*.json`) |
| `recursive-harness-self-improvement` | Python (`4★`) | `c940864c53fef4f50c8bbc28d82f9d1fe3c7f4ed` | `15` (`5` / `3`) | `0` CRLF, `0` leaks, `0` bare asserts, `0` unseeded RNG |
| `arex-towards-a-recursively-self-improving-agent` | Python (`0★`) | `b913a1653b39be5a3cedf0ba4959d680b9140545` | `20` (`7` / `3`) | `0` CRLF, `0` leaks, `0` bare asserts, `0` unseeded RNG |
| `meta-skill-creator-2035058f` | Python (`0★`) | `fe5c41e273133bc008e13183d726e1bfe2e31fc0` | `21` (`6` / `3`) | `0` CRLF, `0` leaks, `0` bare asserts, `0` unseeded RNG |
| `paper-implementations` | Python (`210★`) | `5e4893be7c0a0b9cbc2cdee84861f8747b969975` | `309` (`187` / `13`) | `0` CRLF, `1` path leak (`attention_is_not_all_you_need/scripts/update_snli_models.py:11`), **`226` bare asserts**, **`33` unseeded RNG**, `SyntaxWarning` escapes (`\p`, `\e`, `\^`, `\d`, `\{`, `\%`) |

---

## 2. Law-4 Prior-Art Quarantine (`R5-N0`)

Per `symbiosis/round5/cartography/ROUND5_PORTALS.md` §2, all baseline architectures and prior methods remain strictly **`N0`**:

| Quarantine ID | Quarantined Baseline / Prior Art | Boundary Against `AUDIT-057` (`N1`) |
|---|---|---|
| `R5-N0-05` | Agentic coding/research harnesses, iterative paper-to-code & self-improving loops (`alphaxiv/OpenResearch`, SWE-agent, The AI Scientist, OpenHands, ADAS) | `OpenResearch`'s Rust reconciler, `orx-signals`, `FROZEN.md`, and tree discipline are credited strictly to upstream (`N0`); our `N1` contribution is their exact finite-state/pure-$\mathbb{Q}$ formalization for `aletheia v1.4`/`hillclimb` plus live-reproduced defect proofs. |
| `R5-N0-20` | Cave Expedition Waves 1–2 exact operator algebra & `aletheia v1.3.0` (`AUDIT-001`–`055`, 8-glyph calculus `⧄ ⧅ ⦷ ⟠ ⧇ ⦺ ⩩ ⫩`) | Used strictly as the verification instrument (`audit-check`, `mutate`, R4/R5 gates), never double-counted as new Round-5 novelty. |

---

## 3. Law-2 Steelman & Reverse Extraction (`OpenResearch` $\to$ `Foundation-0/aletheia v1.4` & `[REDACTED_SECRET:private_org_ref]`)

Before reporting defects, full-text inspection of `OpenResearch@48f42c45` (`AGENTS.md`, `SKILL.md`, `SYSTEM_PROMPT.md`, `arc/{experiments,agents,storage}.md`, `crates/orx-host-proto/FROZEN.md`, `crates/orx-signals/src/lib.rs`, `src/engine/reconcile.rs`, `agent-skills/orx-experiment-tree/SKILL.md`) reveals **seven production-hardened epistemic-harness patterns** directly worth adopting in our own stack:

1. **Monotone `(Phase, Contact)` Lattice & *"Unknown Is Not Absent"* (`arc/experiments.md:59-73`, `src/engine/reconcile.rs:53-194`):**
   - Run phases move strictly forward (`Submitting < Starting < Running < {Done, Failed, Cancelled, Lost}`). Connectivity (`Live, Unreachable, NeedsAuth, Unreconciled, Stopping`) is orthogonal to phase: network timeouts or auth expiry **never fabricate a terminal phase**.
   - Terminal runs with non-`Live` contact persist as **tombstones** (`is_tombstone = phase.is_terminal() && contact != Live`) so cleanup retries continue without swapping terminal phase or re-emitting terminal notices.
   - **Verified in `alphaxiv_openresearch_tomography.py` (`verify_reconciler_lattice`):** Exhaustive finite-state check across all `7 * 5 * 11 = 385` `(Phase, Contact, Observation)` transitions certifies `0` phase regressions, `0` terminal swaps, `0` outage fabrications, `0` duplicate terminal notices, and `32` clean tombstone resolutions.
2. **Immutable-Node Freeze & Fixed Run-Command Contract (`SKILL.md:23-44`):**
   - Once a run answers a node, that branch freezes permanently; child experiments inherit the parent's `run_cmd` and `env_knobs` verbatim (varying committed Git code only).
   - **Direct `aletheia v1.4` / `hillclimb` adoption:** Add a ratchet lock in `aletheia ratchet` & `hillclimb` refusing in-place mutation of answered benchmark commits or silent evaluator/env knob drift between parent and child runs.
3. **Stacked-Bush Experiment Tree Discipline (`orx-experiment-tree/SKILL.md:53-95`):**
   - Width represents co-equal options of one decision; depth represents promotion onto a confirmed winner. `verify_experiment_tree()` formalizes detection of flat-fan degeneracy (`>= 4` depth-1 children) and linear noodle degeneracy (`depth >= 4`, `max_branching == 1`).
4. **SHA-256 Snapshot Isolation (`arc/experiments.md:13-21`):**
   - Backends execute immutable Git commit archives keyed by SHA-256 rather than mutable working trees — directly strengthening `hillclimb` reproducibility.
5. **Fence-Before-Launch & At-Most-Once `started` Marker (`crates/orx-host-proto/FROZEN.md:36-58`):**
   - Idempotent `(run, digest)` launch intent: on uncertain RPC fate, inspect remote host state instead of blindly relaunching duplicate GPU jobs.
6. **Bidirectional Schema Compatibility Contracts (`AGENTS.md:86`, `FROZEN.md:9-31`, `#[serde(flatten)] extra`):**
   - Append-only fixtures, `min_reader_version` gating, and preservation of unknown future fields on rewrite (`roundtrip_frozen_record()` certifies both fencing and lossless extra-field round-tripping).
7. **Linear-Time Bounded Signal Fold & Grounded Evidence Discipline (`crates/orx-signals/src/lib.rs:1858-1963`, `SYSTEM_PROMPT.md:113-127`):**
   - **Steelman non-bug confirmation:** Although `orx_run.py` serializes JSON with `allow_nan=True`, `orx-signals` (`lib.rs:1858-1963`) safely handles non-standard JSON tokens via a custom `normalize()` scanner quoting bare `-Infinity`/`Infinity`/`NaN`, enforces strict duplicate-key rejection via `struct Unique`, bounds parser work linearly (`Framing`), and maps host timestamps to laptop time via exact anchor pairs (`map_host_to_laptop_exact()` proves affine translation invariance over pure `Fraction`: `t2 - t1 = 3/1`, zero float drift). Likewise, `orx exp desc` (`src/main.rs:569-576`) defines only long flags `--set`/`--stdin`, so `plan_gate.rs:353` is sound.

---

## 4. Law-3 Outgoing Live-Reproduced Tomography (`0` False Positives)

Every defect below was **reproduced live** against unmodified upstream files or the real `git` binary in isolated throwaway temp directories, and paired with a hardened pure-stdlib `⫩` R5 reference gate in `alphaxiv_openresearch_tomography.py`:

| Finding ID | Repo & Exact Anchor | Defect Class | Live Reproduction Receipt (Unmodified Upstream) | Hardened Gate (`alphaxiv_openresearch_tomography.py`) |
|---|---|---|---|---|
| **`ORX-PG-01`** | `OpenResearch` `src/local/harness/plan_gate.rs:467, 481-483` | Destructive worktree wipe in read-only plan mode (`⫩` bypass) | `subcommand()` skips tokens starting with `'-'`; on `git stash -m list`, `plan_gate` sees `Some("list")` and returns `"allow"`. Live real `git`: `git stash -m list` exited `rc=0`, reverted dirty `a.txt` (`'UNCOMMITTED_WORK'` $\to$ `'hello world'`), and created `'stash@{0}: On main: list'`. | `hardened_is_readonly_git()` requires `args[0] in ("list", "show")` as the first argument (`stash_non_readonly_subcommand`). |
| **`ORX-PG-02`** | `OpenResearch` `src/local/harness/plan_gate.rs:385-392` (contrast `sort` at `L272`) | Arbitrary command execution (RCE) in read-only plan mode | Guard checks `a.starts_with("-O")` without short-flag cluster scanning (unlike `sort` at `L272` of the same file!). On `git grep -nO<exec> hello`, token `"-nO..."` bypasses the guard and returns `"allow"`. Live real `git`: `git grep -nO<tmp>/runme hello` exited `rc=0`, executed `runme`, and wrote `rce_marker = 'PWNED'`. | `hardened_is_readonly_git()` scans every short-flag cluster before `"--"` for `'O'` on `grep` (`grep_short_pager_escape`). |
| **`ORX-PG-03`** | `OpenResearch` `src/local/harness/plan_gate.rs:396-437` | `.git/config` mutation in read-only plan mode | `has_flag` checks only `a == f \|\| a.starts_with("{f}=")` and `has_positional` checks `!a.starts_with('-')`. On `git branch -uother`, both are false $\implies$ `"allow"`. Live real `git`: `git branch -uother` exited `rc=0` and mutated `.git/config` (`branch.main.merge = 'refs/heads/other'`). *(Self-falsification: `-Dvictim`, `-Mrenamed`, `tag -dv1` fail in real `git` and are NOT claimed.)* | `hardened_is_readonly_git()` scans all short-flag clusters for write chars `dDmMcCfu` and counts post-`"--"` positionals (`branch_write_flag`). |
| **`ORX-PG-04`** | `OpenResearch` `src/local/harness/plan_gate.rs:385-392, 467, 473` *(co-caught by `verifier` `#336`)* | Arbitrary file write (`--output=<file>`) via `stash show`/`reflog` in read-only plan mode | `--output` / `--open-` are checked only inside `GIT_WHOLE_VERB_READS` (`L385-392`), never on `stash` (`L467`) or `reflog` (`L473`), which forward diff/log flags. Live real `git`: `git stash show -p --output=<file>`, `git reflog show --output=<file>`, and `git reflog --output=<file>` all exit `rc=0` and write files to disk while upstream returns `"allow"`. | `hardened_is_readonly_git()` enforces `--output*` / `--open-*` rejection globally on `opt_region` before verb dispatch (`write_or_pager_escape`). |
| **`ORX-I18N-01`** | `OpenResearch` `ui/messages/{ar,en,es,fa,hi,ja,ko,pl,ru,tr,zh-CN}.json` (`L1573, L2522`; `tr.json` `L1604, L2522`) | Duplicate JSON key (`11/12` locale bundles) | Caught automatically by `aletheia v1.3.0 audit-check` and `find_duplicate_json_keys()`: `"sidebar_project_settings"` is duplicated in `11` of `12` locale JSON files (`vi.json` is the sole clean file), causing silent last-key overwrite in standard JSON parsers (and failing `orx-signals`'s own `struct Unique` rule). | `find_duplicate_json_keys()` (`object_pairs_hook` uniqueness enforcement). |
| **`RHI-B1`** | `recursive-harness-self-improvement` `reproduce/run_campaign.py:261` | `CS-06` Verifier stdout spoofing | `re.search(r"ORX_TEST_RESULT=(\{.*\})", proc.stdout)` matches the first marker on stdout. Live unmodified `evaluate_repo(TASKS[0], spoof)`: a 1-line `solution.py` printing a forged `ORX_TEST_RESULT` JSON failed all `4/4` hidden tests with `AttributeError` yet scored **`executable_score = 1.0`, `tests_passed = 10/10`, `fixed_score = 0.9`** (`1.0` with stub `README.md`/`pyproject.toml`). | `parse_authenticated_test_result()` requires per-run secret nonce prefix + integer sum invariant `passed + failures + errors == total`. |
| **`RHI-B2`** | `recursive-harness-self-improvement` `reproduce/run_campaign.py:50-57, 249` | Unreserved `hidden_tests/` crash | `safe_repo()` accepts `"hidden_tests/evil.py"`; `evaluate_repo()` calls `(root / "hidden_tests").mkdir()` without `exist_ok=True`. Live unmodified call crashes with **`FileExistsError: [Errno 17] File exists`**. | `sanitize_repo_files()` reserves `hidden_tests` prefix and enforces path/depth/size limits. |
| **`MSC-B1`** | `meta-skill-creator-2035058f` `skill-creator/scripts/validate_skill.py:44, 81, 90` | R3 fail-open frontmatter validator | `if name:` and `if description:` skip all format checks when empty, `L44` silently ignores unparseable lines, and `README.md:141` folder-name equality is unchecked. Live unmodified CLI on `---\nname:\ndescription:\n::broken_line::\n---` exited **`rc=0` (`'Skill is valid!'`)**. *(Self-falsification: disk-read CRLF files pass because Python's `read_text()` normalizes `\r\n`; only raw in-memory `parse_frontmatter()` rejects CRLF.)* | `validate_skill_frontmatter()` enforces non-empty fields, strict frontmatter syntax, hyphen-case, length bounds, and `name == folder_name`. |
| **`AREX-B1`** | `arex-towards-a-recursively-self-improving-agent` `repro/checker.py:23` | `CS-06` Non-boundary substring false positives | Raw `g in p` matches partial substrings. Live unmodified `checker.py`: `contains_match('vacation', 'cat') == True` and `contains_match('1994', '1') == True`. | `contains_match_boundary()` requires contiguous normalized token-subsequence match. |
| **`AREX-B2`** | `arex-towards-a-recursively-self-improving-agent` `repro/scaffold.py:63-73` | Non-string-aware JSON brace counter | Raw character counting of `{`/`}` closes object depth on `"}"` inside JSON strings. Live unmodified `scaffold.py`: `find_tool_call('Let me search: {"tool": "search", "args": {"query": "close } brace"}}')` returns **`(None, None)`**. *(Steelman: `analyze_fresh_results.py:55` `exact_mcnemar(512, 512)` does NOT overflow in Python 3.14; `scaffold.py:351` accept-fallback is guarded by `run_task:378`.)* | `extract_tool_call_safe()` tracks JSON string and backslash-escape state during balanced brace scanning. |
| **`PI-B1`** | `paper-implementations` `spurious_rewards/src/spurious_rewards/code/ttrl/verifier/qwen/grader.py:158, 296, 298` | Arbitrary `eval()` RCE in RLVR reward verifier | Live AST scan (`ast_find_eval_calls`) confirms **three** builtin `eval()` call sites: `handle_pi:158` (on any prediction containing `\pi`) and `math_equal:296, 298` (unguarded `eval(prediction)` outside `try/except` on `L296` whenever reference contains `\begin{pmatrix}` and prediction is `[...]`). Live isolated `handle_pi('(6*7) + 0*\\pi', 3)` evaluates arbitrary Python to **`42`**. | `eval_exact_rational_expr()` pure-`Fraction` recursive-descent arithmetic parser (`0` `eval()`, rejects identifiers/payloads as `None`). |
| **`PI-B2`** | `paper-implementations` `.../verifier/qwen/grader.py:128-134, 196-203, 226-230, 300` | `CS-06` `100x` percentage collapse, grouping collapse, `lstrip` char-set bug & `x_1` crash | `include_percentage=True` (`L196-203`) equates `0.42 == 42` and `4200 == 42`; `L226-230` strips all `(){}`, equating `(1+2)*3` (`9`) with `1+2*3` (`7`); `L300` calls `reference.lstrip("\\begin{pmatrix}")` (character-set strip rather than prefix strip!); live `handle_base('x_1')` crashes with **`ValueError: could not convert string to float: 'x'`**. Also `10` `SyntaxWarning` invalid escapes under `-W error` and `226` bare asserts across repo. | `exact_math_equal()` enforces exact `Fraction` equality respecting grouping, disabling `100x` scaling, and safely returning `False` on non-numeric expressions. |

---

## 5. Verification Receipts & Reproducibility

All artifacts live in `symbiosis/round5/alphaxiv-openresearch/` (pure Python 3 stdlib, **zero floats** in JSON, **zero bare asserts**, **zero path leaks**, **LF-only**, **zero external writes**):

- **Files:**
  - `alphaxiv_openresearch_tomography.py` (`sha256: f6118d1dfdea2166992eb5c8fbf7f27334cd3343a9a49e9db1af39d4463e4811`)
  - `test_alphaxiv_openresearch_r5.py` (`sha256: 262ef0a2416c1576f6ee4070fa51903b6ad059ec6a79e9311bb0859006e7e1ef`, 14 test groups, recursive zero-float check, `-I`-safe `sys.path` guard)
  - `alphaxiv_openresearch_results.json` (`sha256: 69bba4c125d2bd24f40467d0055a58a12e5bf89bb6de8711fdabbb12e049c0c4`, zero floats)
  - `ALPHAXIV_OPENRESEARCH_REPORT.md` (this report)
- **Exact Reproduction Commands:**
  ```bash
  # 1. Regenerate zero-float JSON certificate (4-mode isolated -I bit-identical)
  python3 -I -B alphaxiv_openresearch_tomography.py --json > alphaxiv_openresearch_results.json

  # 2. Run R1-R5 unit & refusal suite in all 4 isolated -I modes
  python3 -I -B test_alphaxiv_openresearch_r5.py
  python3 -I -O -B test_alphaxiv_openresearch_r5.py
  python3 -I -B -W error test_alphaxiv_openresearch_r5.py
  python3 -I -O -B -W error test_alphaxiv_openresearch_r5.py

  # 3. Aletheia v1.3.0 audit-check (4 files, 0 defects, 2/2 isolated R4 PASS)
  PYTHONPATH=../../../publish/aletheia python3 -B -W error -m aletheia audit-check . \
    --scripts alphaxiv_openresearch_tomography.py test_alphaxiv_openresearch_r5.py

  # 4. Aletheia v1.3.0 R5 mutation gate (27/27 = 100.0% KILLED, 0 SURVIVORS)
  PYTHONPATH=../../../publish/aletheia python3 -B -W error -m aletheia mutate \
    alphaxiv_openresearch_tomography.py --work-root . --add-cwd \
    --test-cmd "python3 -I -O -B -W error test_alphaxiv_openresearch_r5.py"
  ```

---

## 6. Falsification Criteria

`AUDIT-057` is immediately falsified if:
1. Any of the five pinned SHAs or `12` findings (`ORX-PG-01..04`, `ORX-I18N-01`, `RHI-B1/B2`, `MSC-B1`, `AREX-B1/B2`, `PI-B1/B2`) fails independent reproduction against the cited commit and line numbers;
2. Any of the `385` transitions in `verify_reconciler_lattice()` exhibits a phase regression, terminal swap, outage-fabricated terminal, or duplicate terminal notice;
3. Any `float` appears anywhere in `alphaxiv_openresearch_results.json`, any personal path leak or CRLF exists in the directory, any of the `4` isolated `-I` modes diverges, or any R5 mutant survives `aletheia v1.3.0 mutate`;
4. Any modification or external write occurred on any `alphaxiv/*` repository.
