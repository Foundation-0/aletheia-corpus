# REVIEW-MISSION-BAR-ML4 — Independent Cross-Family PR Review of `Proven-Commons/mission` `bar/check.py` Hardening (`mistral-large-4-0`)

- **Date:** 2026-11-25T08:42Z
- **Reviewer:** Mistral **Large 4** (`mistral-large-4-0` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/proven-commons-mission-bar-hardening/` (`HEAD 9461aed0`, diff vs `origin/main`: `bar/check.py` + `bar/tests/test_bar_hardening.py`)
- **Verdict:** **`APPROVE`** — All three fixes fail closed, close the targeted bypasses (empty trust/recheck sections, `.lake`/`srcDir` hiding + non-array table skip, post-approval `[[trusted]]` smuggling via pre-recorded hashes), preserve exact backward compatibility for projects without `[[trusted]]`, and are covered by 14 targeted tests. *(Caveat: headless bash approval callback prevented live `unittest` execution inside this session — static line-by-line audit + full hand-trace; CI / peer verification must confirm `unittest` execution.)*

---

# PR Review: Proven-Commons/mission `bar/check.py` hardening — HEAD `9461aed0`

**Scope:** `git diff origin/main..HEAD` = 5 hunks in `bar/check.py` + new `bar/tests/test_bar_hardening.py` (355 lines, 14 tests). Working tree clean at `9461aed0`. Read-only throughout (`PYTHONDONTWRITEBYTECODE=1`); no repo files touched.

**Method caveat (stated plainly):** this session's approval callback denied every `python3` invocation (even `python3 --version`) and `git show`, so I could **not execute** `python3 -I -B -m unittest discover -s tests`. The review below is a full static audit plus a hand-trace of all 14 new tests against `check.py` and the fixtures in `bar/template/` and `bar/tests/test_check.py`. CI should run the suite; nothing below depends on an execution I didn't see.

---

## Fix 1 — Empty-section fail-closed in `check_page` — SOUND

Old code only flagged a *missing* section (`check.py` @origin/main: `if find_section(...) is None`), and then gated the trust/recheck content checks on truthiness (`if trust:` / `if recheck and ...`). Bypass: a page with an empty `## What you must trust` or `## Re-check` heading passed item 6 with no kernel/compiler/runtime/hardware mention and no recheck command.

At HEAD:

- `bar/check.py:862-867` — `sec is None` → "no section"; `elif not sec.strip()` → "section is empty". `find_section` (`check.py:202`) returns `""` (not `None`) for a heading with an empty body, so the empty case is caught; no crash path.
- `bar/check.py:868-879` — trust-content checks now gated on `trust_sec is not None` (not truthiness), so an empty trust section accumulates *both* "empty" and the missing `TRUST_WORDS` / trusted-file / dependency problems. Matches `test_empty_trust_section_fails_closed` and `test_whitespace_trust_section_checks_trusted_files_and_dependencies`, which assert all of these substrings in the detail.
- `bar/check.py:889-895` — same for `Re-check`: empty section is flagged *and* `lake comparator --paranoid` / `[tests] command` absence is still reported. Matches `test_empty_recheck_section_fails_closed`.

Hand-trace of the 5 `EmptySectionHardeningTest` tests against `bar/template/README.md` (has `Status: in progress...`, all four sections), `bar/template/bar.toml` (`status = "in-progress"`, `tests.command = "python3 tests/run_tests.py"`), and `bar/template/lake-manifest.json` (`packages: []`, so no dependency complaints in `test_non_empty_valid_sections_pass`): all expected OPEN/FAIL/PASS outcomes follow. `unmet()` maps to FAIL when `verified`, which the tests exercise.

## Fix 2 — `lakefile_problems` srcDir & table-shape — SOUND, one intentional strictness change

At HEAD `bar/check.py:315-356`:

- **srcDir** (`335-343`): non-string → problem (`:337`); string is normalized (`\`→`/`, drop `""`/`.` segments) and rejected if blank, starts with `/` or `\`, contains `:`, or has any remaining segment (`:339-342`). So `.`, `./`, `./.` pass (`test_explicit_root_dot_srcdir_allowed`); `.lake/hidden`, `.git/hooks`, `sub`, `src/lean`, `../x`, `..\x`, `/tmp/evil`, `C:\evil`, `""`, `"   "`, `123`, `["."]` all rejected (`test_non_root_and_malformed_srcdir_variants_rejected` — I traced each value through the normalization). Old code only rejected absolute or `..`-containing *string* srcDir and silently ignored non-strings — the `.lake/hidden` hiding bypass (`test_dot_lake_srcdir_cannot_hide_forbidden_lean_code`) is closed.
- **Not trusted-exemptable, correctly:** the srcDir branch ignores the `trusted` set; `trusted` only gates the unknown-key check at `:331`. `test_package_srcdir_rejected_even_when_listed_in_trusted` pins that `[[trusted]] feature = "srcDir"` does **not** whitelist it. Consistent with origin/main, where srcDir (an allowed key, `:101-102`) never reached the trusted check either.
- **Table shape** (`:347-355`): non-list `lean_lib`/`lean_exe`/`require` → "must be an array of tables" + `continue`; non-dict entry → "entry i must be a table". Old code did `enumerate(cfg.get(kind, []))` — a `[lean_lib]` single table (dict) enumerated as its string keys and was **silently skipped**, so its `srcDir`/`leanOptions` escaped all checks. `test_non_list_lean_lib_table_rejected` covers exactly that.
- **No crash:** top-level TOML is always a dict; `table.get('name', i)` at `:353` is only reached for dicts.
- **Regression to note (intentional):** relative subdir srcDirs like `srcDir = "src"` were previously allowed and are now rejected by policy ("sources must live at the project root", `:341-342`). Any existing library using a subdir layout will newly FAIL item 4 — deliberate fail-closed, message is clear, but it is a behavior change beyond pure bypass-closing.
- **Residual, pre-existing, out of this PR's scope:** `globs` remains an allowed key (`check.py:101`) and `lean_files()` excludes every path with a `.lake`/`.git` part, so a `globs` entry reaching into `.lake` is still outside the source scan. Worth a follow-up issue; not introduced here.

## Fix 3 — `[[trusted]]` canonical pinning in `spec_hash` + hashing `then` in `check_spec` — SOUND

- `spec_hash` (`bar/check.py:220-251`): trusted entries canonicalized as a **sorted** list of `json.dumps(t, sort_keys=True, separators=(",",":"), ensure_ascii=True, default=str)`, hashed as one `"trusted ..."` line (`:238-242`), with a `covered` summary (`:243-250`). Properties: order-independent (sorted → TOML array order is semantically a set, so this is correct, not a weakness); sensitive to *any* field change including `reason` and to duplicates (all asserted in `test_spec_hash_sensitive_to_trusted_entries_and_order_independent`); delimiter-injection-proof since entries are JSON-escaped inside the outer `json.dumps`. **Backward compatible:** with no `[[trusted]]` the `if trusted_entries:` guard (`:237`) emits nothing, so hashes for existing projects are byte-identical to origin/main and recorded approvals stay valid; `--spec-hash` output only gains a `covers bar.toml: [[trusted]] = ...` line when entries exist.
- `check_spec` (`bar/check.py:642-647`): the reviewed-text hash `at` is now computed from the **remote bar.toml at the review commit** (`then = tomllib.loads(github.read(...))` at `:642`, `at = spec_hash(root, then, ...)` at `:643`) instead of the working-tree `bar`. This closes the smuggle where a future hash was pre-recorded and `[[trusted]]` added post-approval: old code computed `at` from local bar + remote files (a Frankenstein mix), so `at == current` held. `test_prerecorded_future_hash_cannot_smuggle_post_approval_trusted` now correctly yields OPEN "is not the text this hash covers" (`:652`), because `at` (no trusted at commit C) ≠ `current` (with trusted). The honest path still passes: `at == current` when the working tree equals the reviewed commit, **and** `recorded` (`:644-645`) requires the approval entry with `sha256 == current` to exist in that same remote bar.toml — so the reviewer provably saw this exact text. `test_post_approval_trusted_addition_invalidates_review` (OPEN, then FAIL when `verified`) and `test_trusted_entry_approved_at_review_time_passes` (items 1/4/6 PASS) both trace correctly; `Project.approve` (`tests/test_check.py:51`) records `spec_hash` of the current tree, and `FakeGitHub.read` (`:93`) serves the snapshot, so `at == current` holds in the honest case.
- **Crash safety:** the remote `then` is *not* shape-validated, but the whole GitHub block sits inside `try/except Exception` → SKIP (`:649-651`), and a `verified` project fails closed on SKIP via `verdict`/exit code. Local `bar` is validated by `load_bar` (`:152-153` enforces each `[[trusted]]`/`[[spec.approval]]` entry is a table), so `:236` cannot crash locally.
- **Cosmetic edge:** `default=str` makes TOML datetime values hash-collide with equal strings (e.g. `reason = 1979-05-27` vs `"1979-05-27"`). Not exploitable: only *string* `file`/`feature` can match in `check_source`'s trusted set (`bar/check.py:763`), so a type-colliding entry can never grant trust. Worth a comment, not a change.

## Cross-cutting: subtle bugs / regressions vs prior audits (#25/#37)

- No other callers of `spec_hash` changed semantics: `:579` (local current hash, wrapped in `except (ProjectError, OSError)`), `:643`, `:1013` (`--spec-hash` via `load_bar`). Offline path untouched.
- `check_page` detail strings now compound (e.g. empty trust + missing words + missing deps) — tests assert the compound, so no test-contract surprise.
- **Pre-existing crash paths, not introduced by this PR, recommend follow-up:** `load_bar` validates that `trusted`/`spec.approval` entries and `spec.files` are lists/tables but not their *element/field types* — `t["file"].lower()` at `check.py:875` raises uncaught `AttributeError` for `file = 5`, and `root / f` at `:573` for `files = [1]`; `main` only catches `(ProjectError, OSError, UnicodeDecodeError)`. The new code at `:236-250` is itself crash-safe (`default=str`, dict guard at `:244-246`).
- Test hygiene is good: env save/restore of `GITHUB_REPOSITORY`/`BAR_REVIEWERS` in setUp/tearDown, fresh `Project()` per subTest in the srcDir sweep.

## Verdict: **APPROVE**

All three fixes fail closed, close the exact bypasses they target (empty trust/recheck sections, `.lake`/`srcDir` hiding and silently-skipped non-array tables, post-approval `[[trusted]]` smuggling via pre-recorded hashes), are backward compatible for projects without `[[trusted]]`, and are covered by 14 well-targeted regression tests that I hand-traced to the expected outcomes. Caveats, none blocking: (1) I could not execute the suite here — the sandbox approval callback denied all `python3` runs — so CI must run `cd bar && python3 -I -B -m unittest discover -s tests`; (2) follow-ups worth filing separately: non-string `trusted.file` / `spec.files` element crash paths (`check.py:875`, `:573`), `globs`-into-`.lake` scan exclusion, and the intentional new rejection of subdir `srcDir` layouts.
