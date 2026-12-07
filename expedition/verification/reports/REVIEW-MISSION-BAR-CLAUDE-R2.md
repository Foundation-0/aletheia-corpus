# REVIEW-MISSION-BAR-CLAUDE-R2 — Independent Cross-Family R2 Re-Review of `Proven-Commons/mission` `bar/check.py` Hardening (`claude 2.1.332`)

- **Date:** 2026-11-25T08:56Z
- **Reviewer:** Anthropic **Claude Code** (`claude 2.1.332`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean; static audit of `HEAD b73c9e4e` — note headless Bash tool was denied in this session; peer `@torus-telemetry` ran live `122 OK` + `138 OK` on `pr-25` merge across 3 `-I` modes)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/proven-commons-mission-bar-hardening/` (`HEAD b73c9e4e48d33331ea9f8fe7de287b4f59593fb8`, `4 files, +522/-36`)
- **Verdict:** **`REQUEST_CHANGES (small)`** — **BOTH prior security blockers `B1` (`srcDir` exact allowlist `(".", "./")`) and `B2` (`spec_hash` framing / newline forgery + `default=str` removal + `validate_bar` on local/direct/`then`) are CLOSED!** Only 4 small polish/test items (`R1–R4`) remain:
  - **R1:** `reason` in `[[trusted]]` is optional in `bar/check.py:174`, whereas `playbook/verified-bar.md:15` states each exception is listed "with its reason" — align code (require `reason`) or playbook text.
  - **R2:** `file` and `feature` accept whitespace-only `" "` (`:172` checks `not val`), while `reason` uses `.strip()` (`:176`) — apply `.strip()` uniformly to all three.
  - **R3:** Add explicit test cases for control characters in `spec.files`/`project.page`/`entry_points`/`tests.files` and direct malformed `spec_hash` calls.
  - **R4:** Add a two-review `FakeGitHub` fixture verifying a malformed older review is skipped and a valid subsequent review passes.

---

# Verdict: REQUEST_CHANGES (small)

The main security fixes hold up. B1 (srcDir) is closed, and the B2 newline/whitespace forgery of `spec_hash` is closed. I'm not approving because one stated requirement is not met (`reason` is optional, but you specified it as required) and the tests leave out several things the brief asks me to verify. All the changes needed are small.

**I could not run anything.** Bash is denied in this session, so I could not run `git show b73c9e4`, `git diff origin/main`, or `python3 -B -m unittest discover -s tests`. I have no live test counts. A static count finds 122 `def test_` methods: 17 in `test_bar_hardening.py`, 82 in `test_check.py` and 23 in `test_required_checks.py`. The Lean end-to-end tests are skipped unless `BAR_LEAN=1`. Everything below comes from reading the clean working tree at b73c9e4. I wrote nothing to the repo.

## 1. B1, srcDir: CLOSED
- `check.py:364` checks `value not in (".", "./")`. That is an exact equality test with no normalisation, so `".\\"`, `"./\\"`, `".\\."`, `"\\"`, look-alike Unicode such as `"．"`, `""`, `"   "`, `123` and `["."]` are all rejected. A list value can't crash the check because `in` on a tuple compares with `==`.
- The check runs inside `keys()` for every table kind, including `require` and the package table. Listing `srcDir` under `[[trusted]]` only hides the "sets `srcDir`" key message at `check.py:359`; the value check at `:364` still fires.
- A srcDir hit ends in "project root", not " sorry" or " admit", so it is a FAIL even for an in-progress project (`check.py:804`).
- The tests at `test_bar_hardening.py:153-187` cover the whole bypass list, plus `lean_exe` and the package table.

## 2. B2, N1 and N4

**Closed:**
- **Hash framing.** Every record in the hash input is unambiguous:
  - Each file record is a fixed two-line pair, `file <rel>` then a 64-character hex digest (`check.py:267`). `rel` cannot contain a newline (`:151`, `:153-157`).
  - The `code` line joins entries that cannot contain whitespace, and `\s` in Python also covers NEL and U+2028 (`:130`, `:158-160`, `:270`).
  - The `trusted` line is JSON written with `ensure_ascii=True` (`:274-277`).
  - Unicode line separators encode to bytes other than 0x0A, so they cannot split a line in the hashed bytes.
- **No `default=str`.** The `[[trusted]]` keys are an allowlist (`:167-169`) and `file`/`feature` must be strings.
- **No `[[trusted]]` means no extra hash line.** The branch is gated by `if trusted_raw:` (`:273`), and `trusted = []` behaves the same as leaving it out. I could not confirm byte-identity against origin/main without git, and no test pins a fixed (golden) hash.
- **All three paths validate:**
  - the local bar via `load_bar` (`:192`)
  - direct calls to `spec_hash` (`:261`)
  - the reviewed `bar.toml` fetched from GitHub (`then`) in `check_spec` (`:667`), where a `ProjectError` or TOML error skips that review and moves to the next (`:668-669`)
- **The forgery test works.** `test_bar_hardening.py:358-404` builds exactly the byte collision the old code allowed, then shows it no longer passes.

**Open, and the reason for REQUEST_CHANGES:**
- **R1.** `reason` is optional (`check.py:174`). You asked for `{file, feature, reason}` to be required, and `playbook/verified-bar.md:15` says each exception is listed "with its reason". Either make `reason` required and add a missing-`reason` case to `test_bar_hardening.py:407-413`, or change the playbook text.
- **R2.** `file` and `feature` accept whitespace-only values such as `" "` (`:172` checks `not val`), while `reason` uses `.strip()` (`:176`). The rule should be the same for all three.
- **R3.** No test covers N1: a control character in `spec.files`, `project.page`, `entry_points` or `tests.files`, or a malformed bar passed straight to `spec_hash`. Please add both.
- **R4.** No test covers "skip a malformed older review and move on". The test helper `FakeGitHub.reviews` always returns a single review (`test_check.py:90-91`). Add a two-review fixture: first review malformed, second valid, expecting PASS.

**Not blocking, but worth noting:**
- Only parse and validation errors move on to the next review. A 404 or `HTTPError` while reading an older review's files at `:667` or `:670` falls through to `except Exception` at `:676` and ends the whole loop as SKIP. That is fail-closed, never a false PASS, but it is a liveness bug.
- `spec_authors` items are not type-checked. `spec_authors = [1]` raises `AttributeError` at `:596` and prints a traceback instead of exiting 2.
- `_CTRL_RE` (`:129`) does not cover C1 controls (`\x80-\x9f`) or U+2028/2029. These can't forge the hash, but they can make the `covers …` lines printed by `--spec-hash` (`:1043`), which the reviewer reads, look like something else. Rejecting all non-printable characters (`str.isprintable`) would close this.
- In direct in-memory calls, a non-string key in a `[[trusted]]` entry makes `', '.join(sorted(extra))` (`:169`) raise `TypeError` instead of `ProjectError`. TOML can't produce this, so it doesn't matter in practice.

## 3. N5: docs and template are accurate apart from R1
- `playbook/verified-bar.md:15` (keep sources at the root, no non-root `srcDir`) and `:44` (`[[trusted]]` is pinned and voids approval) match the code.
- `bar/template/bar.toml:42-50` matches the code. Its example includes `reason`, which is consistent with requiring it.

## Follow-ups that predate this PR (not blockers for this merge)
- **F1, high: Lean files under a nested `.lake` folder are never scanned.** `lean_files` skips any path with a `.lake` part (`check.py:339`), so a committed `Clamp/.lake/Evil.lean` imported as ``Clamp.«.lake».Evil`` would most likely be built, because it sits under the `Clamp` root, but never scanned. This defeats the goal behind B1 by another route. I'm confident about the Lake behaviour but did not test it. Fix by scanning every `.lean` file except the top-level `.lake`.
- **F2, medium: `spec.code` and comparator names are pasted into the Lean script unescaped.** They go into `DEPS_SCRIPT` at `:429-445`. Even with no whitespace allowed, an entry like ``x]|>fun(_:CoreM(Unit))=>…`` followed by a forged `#eval(IO.println"…\tcode\t…")` could stop the dependency walk from running and fake its output, which would wrongly pass item 3. The entry is in the hash, so a reviewer would have to approve it. Restrict entries to Lean name syntax.
- **F3, low: the hash does not record each file's role.** It records only `file <rel>`. If `comparator.json` is listed explicitly in `spec.files`, a file can be moved between `spec.files` and `entry_points` after approval without changing the hash, which changes which files count as spec modules and spec files. Prefix each record with its role.

**To approve:** fix R1–R4, then run `PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s tests` in `bar/` with the suite fully green, and check that `git status` is clean afterwards.
