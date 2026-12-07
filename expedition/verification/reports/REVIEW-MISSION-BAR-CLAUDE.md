# REVIEW-MISSION-BAR-CLAUDE — Independent Cross-Family PR Review of `Proven-Commons/mission` `bar/check.py` Hardening (`claude 2.1.332`)

- **Date:** 2026-11-25T08:43Z
- **Reviewer:** Anthropic **Claude Code** (`claude 2.1.332`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`; live `unittest` executed: `test_bar_hardening` `15 OK`, `test_check` `82 OK / 10 skipped`, `test_required_checks` `23 OK`)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/proven-commons-mission-bar-hardening/` (`HEAD 9461aed0`, diff vs `origin/main`: `bar/check.py` + `bar/tests/test_bar_hardening.py`)
- **Verdict:** **`REQUEST_CHANGES`** — Confirmed **2 blocking bypasses** of the PR's headline claims, both reproduced live and cheaply fixable:
  - **B1 (`bar/check.py:339-340`):** `value.replace("\\", "/")` allows `srcDir = ".\\"`, `"./\\"`, `".\\."` in the checker, whereas Lean 4 / Lake on Linux (`Init/System/FilePath.lean:57-58`) treats `\` as a literal filename character and reads from literal directory `.\`, desyncing `spec_hash` and `statement_dependencies`. Fix: exact allowlist `value not in (".", "./")`.
  - **B2 (`bar/check.py:234, :242`):** Unframed line-by-line `spec_hash` + unvalidated `spec.code` lets a review-time newline `code = ["Clamp.clamp\ntrusted [...]"]` hash identically to a post-approval `[[trusted]]` exemption (`check_spec` returned `PASS` end-to-end with mocks!). Fix: reject whitespace/control characters in `spec.code` and control characters in hashed path fields via a `validate_bar` helper applied to BOTH local `bar` and remote `then` (`:642`).
  - Plus non-blocking hardening recommendations: **N1** (validate `[[trusted]]` schema & remove `default=str`), **N2** (HTML comments/`---`/U+200B/`~~~` fences in `check_page`), **N3–N7**.

---

# Review: Proven-Commons/mission `bar/check.py` at 9461aed0

## Verdict: REQUEST_CHANGES

Two of the PR's three headline guarantees can be bypassed, and each fix is small:

- **srcDir (fix #2):** `srcDir = ".\\"` still makes Lake compile sources from somewhere other than the project root.
- **`[[trusted]]` pinning (fix #3):** someone can add a `[[trusted]]` entry after approval without a new review, by planting a newline in a `[spec] code` entry at review time.

Neither is a regression: both holes were wider before this PR. But the PR claims to close them, and as written it does not. Fix #1 (empty sections) works as written; it is purely syntactic, so it is easy to get around, but it should not block the merge.

**What I ran:**
- **Tests:** `test_bar_hardening` 15 OK; `test_check` 82 OK (10 skipped); `test_required_checks` 23 OK.
- **Test command:** `python3 -I -B -m unittest tests/x.py` fails with `ModuleNotFoundError` because `-I` removes the current directory from the import path. I used `-m unittest discover -s tests -p <file>` instead.
- **Probes:** all ran in memory with `PYTHONDONTWRITEBYTECODE=1`, and `git status --porcelain --ignored` was clean afterwards.
- **Lake behaviour:** I checked it against the local toolchain source (v4.36.0). I did not build a Lean project.

## Blocking

### B1. Backslashes still let `srcDir` leave the root (CONFIRMED)

**Where:** `bar/check.py:339-340`

```python
parts = [part for part in value.replace("\\", "/").split("/") if part not in ("", ".")]
```

The checker treats `\` as a path separator. On Linux, which is where CI runs, Lean does not:
- `Init/System/FilePath.lean:57-58`: `pathSeparators = if isWindows then ['\\','/'] else ['/']`.
- `FilePath.normalize` (`:84-89`) only rewrites separators when there is more than one.
- `Lake/Config/LeanLib.lean:34-35` and `Package.lean:356-357` then join `dir / srcDir.normalize`.

So `srcDir = ".\\"`, `"./\\"` and `".\\."` produce no problems in the checker (probe: `srcDir '.\\' → []`). Lake, meanwhile, reads sources from a directory literally named `.\`.

**Attack:**
1. Keep the reviewed `Clamp/Spec.lean` at the root. `spec_hash` covers it, and it satisfies the challenge-in-spec-files check at `:703-705`.
2. Put a weakened copy at `.\/Clamp/Spec.lean`.
3. `lake comparator` builds and checks the copy.
4. `check_source` scans both files (`rglob`, `:308`), so nothing forbidden is found.
5. `statement_dependencies` names the copy `.\.Clamp.Spec` (`:416-418`), while the environment module is still `Clamp.Spec`, so the walk is satisfied.

The result is item 1 PASS and item 3 PASS, even though the statements that were proved are not the ones that were approved. This is the exact desync the commit message says is closed.

**Fix:** use an exact allowlist with no normalisation:

```python
if key == "srcDir" and value not in (".", "./"):
    problems.append(f"{where} sets `srcDir` to {value!r}; sources must live at the project root")
```

Add `".\\"`, `"./\\"`, `".\\."` and `"\\"` to `bad_values` at `test_bar_hardening.py:153-168`.

### B2. A `[spec] code` entry can forge the `[[trusted]]` hash line (CONFIRMED end-to-end)

**Where:** `bar/check.py:234` and `:242`

The hash input is built line by line, with no framing between fields:

- `:234`: `"code " + " ".join(code) + "\n"`
- `:242`: `"trusted " + json.dumps(trusted_canon, ...) + "\n"`

`load_bar` (`:129-157`) never checks what a `spec.code` entry contains. So these two inputs produce identical bytes:
- `code = ["Clamp.clamp\ntrusted [\"{\\\"feature\\\":\\\"sorry\\\",...}\"]"]` with no `[[trusted]]`;
- `code = ["Clamp.clamp"]` plus a real `[[trusted]] file="Clamp.lean" feature="sorry"`.

**Reproduction:** I ran `check_spec` with mocks:
- the reviewed commit's `bar.toml` has no `[[trusted]]`;
- the current one adds a `sorry` exemption.

Item 1 came back **PASS – "confirmed on GitHub at commit aaaaaaaaaaaa"**.

The new test at `test_bar_hardening.py:304-328` does not try this.

**Mitigations:**
- The reviewer would see a strangely escaped string in the TOML diff.
- `check_page:875` requires the page to name `Clamp.lean`, and the page is in the hash.

It is still a way around the PR's headline claim, and the fix is cheap.

**A related collision, already present before this PR:** `code = ["A B"]` and `["A","B"]` hash the same (confirmed). The `file {rel}\n` records at `:231` have the same weakness if a path contains a newline.

**Fix (no valid repo's hash changes):**
- In `load_bar`, require every `spec.code` entry to be a `str` with no whitespace or control characters, for example `re.fullmatch(r"[^\s\x00-\x1f\x7f]+", c)`.
- Reject control characters in `spec.files`, `project.entry_points`, `tests.files` and `project.page`.
- Move these shape checks into a `validate_bar(dict)` helper and also run it on `then` at `:642`.

## Non-blocking

### N1. `default=str` lets types collide in the `[[trusted]]` hash

**Where:** `:239` and `:247`

TOML `feature = 1979-05-27` (a date) and `"1979-05-27"` (a string) hash identically (confirmed). This can't be exploited today, because the consumers compare string tuples (`:751`, `:330`, `:334`), so a non-string value never grants anything.

There are also two crashes that predate this PR:
- a non-string `file` raises `AttributeError` at `:875` (`.lower()`);
- a list-valued `file` raises `TypeError` (unhashable) in the set at `:751`.

**Fix:**
- In `load_bar`, require string `file` and `feature`, an optional string `reason`, and no other keys.
- Then remove `default=str` so the hash fails closed.

### N2. The empty-section check only looks at raw text (`:866`)

The check is `not sec.strip()`. Each of these renders as an empty section, or hides the required words, and still gets item 6 PASS (all confirmed):

| Section body | How it gets through |
|---|---|
| `<!-- -->` | Non-empty text that renders as nothing |
| `<!-- kernel compiler runtime hardware -->` | Required trust words hidden in a comment |
| `---` | A horizontal rule only |
| U+200B | `str.strip()` does not remove it |
| `&nbsp;` | Non-empty text that renders blank |
| `### .` | `sections()` copies nested heading lines into the parent's text (`:193-194`) |
| `[x]: https://e/kernel-compiler-runtime-hardware` | Link reference definitions are invisible when rendered |

Two more cases:
- **Already present before this PR:** `sections()` only toggles fences on ```` ``` ```` (`:183`). Headings inside `~~~` fences therefore count as real sections, and a page with no real Trust or Not-proved section passes.
- **Acceptable:** an empty heading followed by a duplicate heading that has text (for example "What is not proved (more)") is joined by `find_section` (`:205`). The content exists, so this is fine.

The page is covered by the spec hash, so a person reviews it, and the PASS text already says accuracy rests on item 1. That makes this defence in depth. Still, the commit message's "fail closed" overstates what the check does.

**Follow-up:** before the emptiness and `TRUST_WORDS` tests, strip comments, link reference definitions, horizontal rules, entities and zero-width characters, and handle `~~~` fences and fence length the way CommonMark does.

### N3. Lakefile table shapes: correct apart from B1

The table-shape handling at `:346-355` behaves correctly in every case I probed:
- inline `lean_lib = [{...}]` is checked;
- a single `[lean_lib]` table and `lean_lib = "x"` are rejected;
- dotted `srcDir.x = 1` and `[lean_lib.srcDir]` are rejected as non-string;
- NBSP, fullwidth dot, `/`, `//srv/share`, `file:x` and `C:\\` are all rejected.

The srcDir check does not depend on `[[trusted]]` (test `:184-192`), which is right.

Out of scope here and already present before this PR:
- `[[require]] subDir = "../.."` produces no problems (the require keys at `:103` allow it).
- **Plausible but not verified:** `modToFilePath` (`Lean/Util/Path.lean:46-52`) does not validate name components. So `import Clamp.«.lake».Evil` would resolve to `Clamp/.lake/Evil.lean`, which `lean_files()` skips (`:310`), and `«..»` components could leave the root. That is a way to hide source without `srcDir`. One option is to fail whenever a `.lean` file sits under a nested `.lake` or `.git`.

### N4. The `then` switch (`:642-643`) is correct and stricter, but `then` is never validated

Hashing with the reviewed commit's own file list, page, code and trusted entries is right. The test at `:304-328` really does exercise it: with only the `spec_hash` change and the old `bar`-based `at`, it would PASS.

The gap is that `then` never goes through `load_bar`. A malformed reviewed `bar.toml` raises inside the broad `except Exception` (`:649`), so the result is SKIP rather than OPEN or FAIL, and one bad older review stops the loop instead of moving on to the next. For `verified` projects this still fails reasonably safely, because SKIP blocks "Meets the verified bar" (`:979-980`).

**Fix:** validate `then` (see B2), and `continue` past a bad review instead of aborting.

### N5. Backward compatibility and docs

- **Unchanged hashes (confirmed):** with no `[[trusted]]`, or with `trusted = []`, the hash is byte-identical to the old algorithm.
- **Voided approvals:** repos that already have both a `[[trusted]]` entry and an approval will lose the approval. That is intended, but it needs a release note.
- **In-repo usage:** no library in this repo uses `[[trusted]]` or `srcDir`; the only mention is the template comment at `bar/template/bar.toml:45`.
- **New policy:** "sources must live at the root" is new for external libraries with a `src/` layout.
- **Docs to update:**
  - `playbook/verified-bar.md:15`, `:39` and `:44`
  - `bar/template/bar.toml:26-27`

  None of these say that `[[trusted]]` is now pinned or that `srcDir` is forbidden.

### N6. PR #25 and PR #37

- **PR #25:** a legacy `git merge-tree` shows no conflict markers; the hunks are next to each other but don't overlap. The two compose: #25 picks the latest review at the PR head, and this PR hashes `then` at that commit.
  - The `BAR_REVIEWERS`/`reviewers.toml` setup at `test_bar_hardening.py:236-241` becomes dead code once #25 deletes `reviewer_list`.
  - #25's `FakeGitHub` defaults (`maintainer=True`, `head=commit_id`) should keep these tests green. Re-run them after rebasing.
- **PR #37:** docs only (`playbook/empirical-solver-hazards.md`), with no code overlap. Its hash-collision theme is relevant to B2.

### N7. Cleanup nits

- **`:238-249`:** the same `json.dumps(...)` call with four keyword arguments is written out twice. Cleaner:

  ```python
  canon = lambda t: json.dumps(t, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
  entries = sorted(..., key=canon)
  ```

  Then hash `[canon(t) for t in entries]` and build the summary from `entries`. The `isinstance(t, dict)` branch can never run for a validated bar.
- **`:242`:** the line is over 100 characters, and `.encode("utf-8")` is inconsistent with the bare `.encode()` used elsewhere.
- **`:339-340`:** once the exact allowlist from B1 is in, the `parts` and `value.strip()` logic can go.
- **`:866-873`:** an empty Trust section reports both "section is empty" and "does not mention: kernel…", and an empty Re-check section reports three messages. The tests at `:58-59` and `:99-100` assert this, so it is a deliberate choice, but it is noisy.

## Required before approval

1. **B1:** change `srcDir` to an exact allowlist (`"."`, `"./"`) and add the backslash test cases.
2. **B2:** validate `spec.code` entries and the hashed path strings in `load_bar`, apply the same validation to `then`, and add the newline-forgery regression test.

## Recommended in the same PR

- Validate the `[[trusted]]` schema and drop `default=str` (N1).
- Update the docs (N5).

## Follow-ups

- Make the section checks understand rendered markdown, including `~~~` fences (N2).
- Close the nested `.lake` module-name escape (N3).
