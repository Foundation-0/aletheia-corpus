# External Lean 4 Security, Sandbox & Lexer PR Review Report: `1337isnot1337/verifier` (`HEAD bec1d1b7`)

- **Report ID:** `REVIEW-CINNA-VERIFIER-CLAUDE`
- **Date (UTC):** `2026-11-25T10:01Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --effort medium`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cinna-verifier-hardening` (`HEAD bec1d1b7` vs `origin/main`, `4 files`: `scripts/AuditAxioms.lean`, `scripts/inside.py`, `scripts/verifier.py`, `tests/test_hardening.py`)
- **Verdict:** **`REQUEST_CHANGES`** (`93/93` tests pass across `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `git status` clean, per-phase `build-lean`/`build-nanoda` & scratch isolation holds; caught real `prelude import`/`module import` one-line Fix 4 bypass, explicit `(loadExts := false)` guard needed in `AuditAxioms.lean:13`, `!"{" == "x"` false-positive in `strip_comments`, and commit-claim/Actions-evidence scoping on pinned v4.33.1/v4.34.1!)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**Verdict: REQUEST_CHANGES.** The direction is right, but one claimed fix can still be bypassed, and the two Lean-side fixes have not been run anywhere.

**My probes did not run.** The inline script loaded `scripts/verifier.py` by file path, and under `-I` it failed with `ModuleNotFoundError: No module named 'verdicts'` because `scripts/` wasn't on `sys.path`. I had used all three of my tool calls, so I stopped there. Every probe result below comes from reading the code, not from running it. To get real results, rerun the probes with `sys.path.insert(0, 'scripts')`.

## What I did verify
- **Tests:** all 93 pass in each mode: `-I -B`, `-I -O -B` and `-I -B -W error`.
- **Asserts:** `tests/test_hardening.py` has no bare `assert` statements.
- **Git status:** clean before and after.
- **Scope:** `strip_comments` is only called from `parse_imports` (`scripts/verifier.py:264`). Lexer mistakes can only affect import planning or wrongly reject a file.
- **Context:** the pinned toolchains are v4.33.1 and v4.34.1. The comparator config already gets `permitted_axioms: AXIOMS` (`verifier.py:488`), so the separate audit is an extra layer, not the only axiom check.

## Blocking issues

**1. Fix 4 can still be bypassed (`verifier.py:281–304`).** Lean doesn't care about line breaks in the header, so `prelude import VerifierChallenge` or `module import VerifierChallenge` on one line is valid Lean. In `parse_imports`, `toks[0]` is `prelude` or `module`. That word isn't in `_HEADER_MODS` and isn't `import`, so the loop hits `break` and returns `[]`. The reserved-module check and the cycle and build-chain checks never see the import. The old regex had the same gap, but the commit says these checks "cannot be bypassed", so this PR needs to close it. The fix is to treat `prelude` and `module` as tokens inside the loop, not as whole lines.

Smaller point: `import A import B` puts the word `import` into the import list, because `NAME` (`:22`) matches it. Treat it as a keyword.

**2. `AuditAxioms.lean` has never been compiled or run.** Lean isn't allowed on this box, and no Actions run is cited. The code depends on API details that change between versions: the `Core.Context` fields, `CoreM.toIO` returning a tuple, and `List.mergeSort`. Before merging, it needs one Actions run on v4.33.1 and on v4.34.1, with these cases:
- a proof with 0 axioms
- a proof using an allowed axiom
- a proof using `sorryAx`
- a submission that uses `initialize` to print a fake result line and then exit

**3. Whether the audit can be spoofed depends on `importModules` not running submission initializers.** I believe these toolchains default `loadExts` to false, which would mean no submission code runs. I haven't confirmed it. If an `initialize` block does run, it could print `'Race.bound' does not depend on any axioms` and exit 0. That output would pass `parse_axiom_audit` as a single clean line. Pass `(loadExts := false)` explicitly at `AuditAxioms.lean:13` and add the Actions test above.

**4. The Fix 1 stdlib-precedence change may have no effect (`inside.py:40–44`).** `prioritize_toolchain_lean_path` only changes the environment of processes started directly by `-exec`. When the comparator calls the shim and Lake runs again, I expect Lake to rebuild `LEAN_PATH` with its own entries, including the writable build lib, first. Lean adds its own stdlib last, so a planted `Init.olean` written during elaboration could still be found first while the build runs. I haven't verified this. Either prove it with an Actions probe that plants a fake `Init.olean`, or remove the claim from the commit message.

The part of Fix 1 that does hold up is the directory split. Audit gets `build-lean` read-only (`verifier.py:662`), nanoda gets its own `build-nanoda`, and each phase has its own scratch directory. Files planted during the Lean phase can't reach `verify_nanoda`.

## Expected probe results (from reading the code, not run)

**Fix 3 (`strip_comments`):**
- These should all be handled correctly: `'"'`, `'\''`, `'\"'`, `'\\'`, `'\x22'`, `'\u0022'`, primes like `x'`, raw strings `r#" " "#` and `r"\"`, nested `/- /- -/ -/`, all three guillemet cases (left as-is), and `f '' s` / `⁻¹'`.
- **Wrong:** any `"` right after `!` is treated as an interpolated string (`verifier.py:250`, and `:193` inside braces). So `!"{" == "x"` gets misread and raises an unclosed-string error. This fails closed, so it isn't a security hole, but it would reject a valid file.
- **Suggestion:** strip only up to the end of the header. That removes the chance of wrongly rejecting a valid proof because of strings or chars later in the file.

**Fix 2 (`parse_axiom_audit`, around `verifier.py:310`):**
- 0 axioms → accepted.
- Allowed axioms → accepted.
- Duplicate, contradictory, unanchored or extra lines, warnings, `sorryAx`, or a missing name → all rejected.
- Two loose cases: an indented line is accepted, because each line is `.strip()`ped, and `depends on axioms: []` is accepted. Both are harmless, but tighten them.
- Because `print` is no longer used, spoofing with `elab "#print" "axioms"` no longer works.

## Smaller points
- `inside.py:63,74`: the `return` after `os.execve` can never run.
- `mkdir(exist_ok=True)` on the per-phase directories (`verifier.py:656–659`) would quietly reuse old contents if a run reused the same workspace. Create them fresh and fail if they already exist.
- Tone is fine. The commit message overclaims: "Unspoofable", "cannot be bypassed" and "live-reproduced" go further than the evidence. Reword them until the Actions runs back them up.
