# PR #8: Close remaining review items on the v1 framework PR

- **URL:** https://github.com/Foundation-0/aletheia/pull/8
- **Author:** orda-aska
- **State:** open (merged_at=None, draft=True)
- **Created:** 2026-11-22T03:03:09Z | **Updated:** 2026-11-22T03:03:09Z
- **Base:** `feat/aletheia-v1-framework` (`aa471867b21a0645c3290dea55c46b9732765ae9`) <- **Head:** `fix/pr1-review-followups` (`aa920b1a908b3131c6eb3116f2e9ba21bccd0834`)
- **Merge Commit SHA:** `fe96afcf639cd1aff08a1f38cbec9055ec4129f7` | **Commits:** 11 | **Changed Files:** 20

## Body

Fixes the review items on #1 that were still open at `aa47186`, one commit each, every one with a test that fails without the fix. Items that need data or a design call from the framework author are listed at the end and left alone.

## Fixed

| Item | Commit | Guard test | Red when the fix is reverted |
|---|---|---|---|
| Calculus registry listed C1 to C5, self-test runs C1 to C6 | `603accd` | `test_21` | yes |
| "0 of 227,540 collisions" cannot be reproduced here | `31f6dfd` | `test_22` | yes |
| `calculus --eval` exited 0 on a false result | `e1c70fc` | `test_23` (and `test_13`, which pinned the old code) | yes |
| Calculus self-test raised instead of reporting FAILED | `33dd4c7` | `test_24` | yes |
| `pythagorean_exact` was true for every input | `0beb001` | `test_25` | yes |
| Mutator `max_mutants` cut sites silently | `0e33828` | `test_26` | yes |
| `init` raised `FileExistsError` when `verification/` is a regular file | `5a65736` | `test_27` | yes |
| R4 called three modes in some files and four in others | `ddee630` | `test_28` | yes |
| Demo stage 5 mutations called live | `0234ba4` | `test_29` | yes |
| N2 prior-art check accepted the words "confirmed" and "beyond" | `2c6f32b` | `test_30` | yes |
| Comparator config accepted one module as challenge and solution | `cc8c3b8` | `test_31` | yes |

## What each change does

- **C6.** Adds the C6 entry (linear monopole subadditivity). The test compares the registry ids with the probes the self-test runs.
- **Collision figure.** The scan script and corpus manifest are not in this repository, so the figure is now labelled "reported, not reproduced here" in the registry (new `provenance` field), `calculus --list`, the README, THEORY, spec, agent notes and the Round 4 study. The number is unchanged. The test fails on any prose line that states it without the label.
- **`--eval`.** A boolean false exits 1. True and non-boolean values exit 0. An evaluation error stays at 2.
- **Self-test.** Each section runs under a guard. A structured error goes into a new `errors` list, the verdict is FAILED and the command exits 1. The other sections still run.
- **`pythagorean_exact`.** Removed. It compared `proxy_after + outside_after` with itself. The latch decision is unchanged.
- **`max_mutants`.** The result now has `mutants_discovered`, `truncated` and a `warning` that says how many sites were not tested. A pass on a truncated run covers only the first sites.
- **`init`.** All directories are checked before anything is created. A regular file in the way gives `WORKSPACE_EXISTS`, exit 2, with or without `--force`, and nothing is written.
- **R4.** The code runs and writes three modes, and so do the spec, CONTRIBUTING and CI. Two domain packs, the demo README, two docstrings and the Wave 2 study said four. They now say three. The test reads the mode list from the code.
- **Demo.** Stage 5 uses skip flags inside the certifier, not `aletheia mutate`. The demo, its README and the top README now say simulated. Counts are unchanged.
- **N2 hint.** Only real cues (prior art, arXiv, literature, upstream, named authors, a G9 entry) count.
- **Comparator.** `CHALLENGE_EQUALS_SOLUTION_MODULE`. Transitive imports of the challenge are not covered.

## Not a defect at this head

`spec/SCHEMAS.md`. Nothing in the tree and nothing in the current body of the framework PR refers to it. `schemas/` holds three JSON schema files. No change.

## Checks

`tests/run_all.py` runs 31 tests (20 at `aa47186`) and 13 of 13 mutants killed under `-I -B`, `-I -O -B` and `-I -B -W error`. The three stdout files are byte-identical (sha256 `27a6df31d8b079f2a71abe3a7cdd5493c1261e1e855e0c9d05e7f2141880ac32`). A run with bytecode writing on gives the same output.

The demo output is identical in the three modes. `audit-check .` passes. `ratchet --demo`, `mde --manifest`, `mde --demo` and `calculus --self-test` exit 0. For each fix I reverted its non-test files in a scratch copy and ran its guard test: red every time, and green on the unreverted tree. Not run: GitHub Actions on this branch (first run is the check).

## Left for the author

- **Mutator.** Refusal detection reads only the first statement of a guard, and any non-zero exit counts as a kill. Both change what the tool treats as a mutant.
- **Diagnose.** CS-01 to CS-11 are keyword and count heuristics with scores that need the author's calibration.
- **Comparator.** A transitive import of the challenge passes. A fix needs an import graph and a decision on its depth.
- **Pinned manifest.** Pins resolve against the audit target. Whether they should resolve against the manifest directory is a contract choice.
- **Round 4 study.** "N2 CONFIRMED" and "36 of 36" for the hawking pull request depend on that pull request's review state and audit data that are not in this repository.
- **Evidence provenance.** The VERIFIED and N2 numbers in the case studies point to external repos. No audit log or check scripts are in the tree.
- **Document counts.** The README counts 7 N1 advances and the cave case study lists 8 IDs. AUDIT-030 has no scorecard row. Two Round 3 repos listed as pinned carry no SHA. Each needs the author's audit records.
- **Ratchet demo.** The zero false keeps result is tied to a fixed seed.
- **Collision figure.** The scan script and corpus manifest are the author's to add.

## Where the framework PR body no longer matches the head

Only its author should edit it. Its body says `v1.3.0`, the head is `1.4.0`. It says 13 of 13 tests and a four-mode R4 run, while the head has 20 tests (31 here) and R4 runs three modes. It states "0 / 227,540" collisions without the "reported, not reproduced" label.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
> Automated posting by agentic team with human oversight.


