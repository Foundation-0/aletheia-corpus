# dales-zelazko-teardown

Independent audit and kernel replay of a claimed counterexample to the Dales–Żelazko conjecture,
with a formalized finiteness dichotomy that says when the conjecture does hold, for researchers in
Banach algebras and for anyone who wants to check the claim or reuse the Lean code.

[Quickstart](#quickstart) · [Usage](#usage) · [Results](#results) · [Limitations](#limitations) · [Paper](paper/main.tex) · [Audit](audit/REPORT.md) · [License](#license)

Status: experimental (public since 2026-12-09; releases v0.1.0 and v0.1.1). Locales: English only. Nothing here has been refereed.

## In one paragraph

On 8 December 2026 a preprint and a Lean 4 file (pull request
[lefttosolve2/open-math-agents#227766](https://github.com/lefttosolve2/open-math-agents/pull/227766))
claimed that the Dales–Żelazko conjecture is false: there is an infinite-dimensional unital Banach
algebra in which every maximal left ideal is finitely generated. We compiled the Lean file with the
platform's pinned toolchain, re-proved its final theorem against our own spelled-out statement of
the conjecture and re-checked it with `leanchecker`: **the counterexample stands**, using only the
axioms `propext`, `Classical.choice` and `Quot.sound`. In place of the conjecture we prove, and
formalize, a dichotomy for finitely generated left ideals of finite codimension. It shows that for
a semilocal Banach algebra whose maximal left ideals are finitely generated, the conjecture holds
exactly when the radical is finitely quasinilpotent, so every semilocal counterexample must have a
radical like this one's. We also audited the preprint: its main theorem is
unaffected, but one corollary has an invalid proof (we give a valid one), its claims of machine
verification and of independent replication overstate the record, and one reference does not
exist.

## Quickstart

Prerequisites: [elan](https://github.com/leanprover/elan) (it installs Lean 4.33.1 from
`lean/lean-toolchain`), git, bash (Git Bash on Windows), Python 3.9 to 3.12 with `numpy==2.0.2`, about
7 GB of disk for Mathlib and the other Lean packages (7.08 GiB measured here,
[evidence/machine.log](evidence/machine.log)), and memory for **one** Lean process at a time (up to
9.0 GB of commit per Lean process on Windows in our runs: most 7.6 to 9.0 GB, `Dichotomy.lean` and
`Corollaries.lean` about 3.1 and 3.7 GB; [evidence/memory-samples.log](evidence/memory-samples.log)).
Tested on Windows 11 and, through CI, on GitHub's Ubuntu runner (the whole replay, our modules with
`leanchecker`, and every test: [evidence/ci-linux-2026-12-09/](evidence/ci-linux-2026-12-09/)). On
Windows the tested entry point is `bash scripts/dev.sh` (`just` was not installed, and may pick WSL's
bash). See [REPLICATION.md](REPLICATION.md).

```bash
bash scripts/dev.sh setup        # or: just setup
bash scripts/dev.sh test         # or: just test
```

On the Windows 11 machine, `bash scripts/dev.sh reproduce` (setup, the steps of `just test`, then
`just axioms`, from a clean build; `just` itself was not installed there) ran from 07:25 to 07:54
UTC on 2026-12-09, while another session also ran Lean on the machine. Among its output were
these summary lines (copied from [evidence/reproduce-console.log](evidence/reproduce-console.log)):

```text
RESULT: PASS (every step exited 0; now run scripts/check_axioms.sh on evidence/replay.log)
RESULT: PASS
NEGATIVE TESTS: PASS (26 of 26 checks as expected)
test_determinism: PASS (two runs with the same seeds, identical output)
test_dev_cli: PASS (8 of 8 cases)
test_dev_lake_order: PASS (3 of 3 cases; evidence/axioms.log unchanged)
test_dev_python: PASS
test_replay: PASS (6 of 6 cases)
test_statements: PASS (8 of 8 cases)
MUTATION TESTS: PASS (13 of 13 baselines passed; 34 of 34 mutants caught)
8/8 passed
STATEMENTS: PASS (180 lines from 48 #check and #print commands, identical to tests/golden/statements.txt)
```

## Usage

| Command | What it does | Output |
|---|---|---|
| `just test` | kernel replay of the upstream proof (`scripts/replay.sh`), axiom check, negative tests of the axiom checker, script tests, mutation tests, Python tests | `evidence/replay.log`, `evidence/negative-tests.log`, `evidence/script-tests.log`, `evidence/mutation-tests.log`, `evidence/experiments.log` |
| `just axioms` | builds every Lean target one at a time and prints and checks the axioms of every reported declaration | `evidence/axioms.log` |
| `just experiments` | the Python checks only | `evidence/experiments.log` |
| `just script-tests` | tests of the scripts with fake `lean`, `lake` and `python` programs (no Lean process starts) | `evidence/script-tests.log` |
| `just mutation-tests` | breaks each safeguard and each tested constant in a temporary copy and checks that a test fails | `evidence/mutation-tests.log` |
| `just reproduce` | setup, then all of the above from a clean `lean/.lake/build`, one Lean process at a time | all of the logs above |
| `just paper` | builds `paper/main.tex` with tectonic | `paper/build/main.pdf`, `evidence/paper-build.log` |

Without `just`, run `bash scripts/dev.sh <command>`. When a step fails, the command prints
`[dev] failed (<exit code>): <command>` and exits with status 1 at the end. `test` still runs its
remaining steps; `build` stops at the first Lean target that fails, `axioms` stops building at the
first failure but still checks the log it wrote, and `reproduce` stops when the Lean setup (`lake exe
cache get`) fails. `build`, `axioms` and `scripts/replay.sh` refuse to start without the prebuilt
Mathlib, which Lake would otherwise compile with many Lean processes at once. An unknown command, an
unknown setup stack or a malformed release version is rejected with status 2 before anything runs,
and `release` ends with status 1 when its commit, tag or push fails (`tests/test_dev_cli.sh`).
`scripts/check_axioms.sh` prints one `FAIL` line for each unapproved axiom, missing, duplicate or
unexpected report, Lean error line or forbidden token and ends with `RESULT: FAIL`; examples are in
[evidence/negative-tests.log](evidence/negative-tests.log).

## Results

| Claim | Level | Where |
|---|---|---|
| The upstream theorem `OMA.disproof : ¬ OMA.S_dales_zelazko_conjecture.main` is accepted by the kernel and `leanchecker`; the formal statement matches the published conjecture. | kernel-checked; fidelity by review | [audit/REPLAY.md](audit/REPLAY.md), paper Section 8 |
| **Theorem A (dichotomy).** If A = S + Ax₁ + … + Axₘ with S finite-dimensional, there is C > 0 such that: if Cᵏμₖ < 1 for some k, where μₖ is the largest norm of a product of k generators, then dim A ≤ dim S·(1 + m + … + mᵏ⁻¹); so if A is infinite-dimensional, then μₖ ≥ C⁻ᵏ for every k and the joint spectral radius is at least 1/C. | kernel-checked | `lean/DZTeardown/Dichotomy.lean`, paper Section 3 |
| **Theorem B.** A semilocal Banach algebra whose maximal left ideals are finitely generated is finite-dimensional if and only if its radical is finitely quasinilpotent. In particular the conjecture holds for such an algebra when its radical is a principal left ideal or is generated by commuting elements. | the "if" direction kernel-checked for a finitely generated radical; the finite generation of the radical and the converse by paper proof; the principal and commuting cases also use the paper fact that elements of rad A are quasinilpotent | `lean/DZTeardown/Corollaries.lean`, paper Section 4 |
| **Theorem C.** For the counterexample algebra the radical consists of quasinilpotent elements, is generated as a left ideal by two elements, is the unique maximal left ideal and has codimension one, and every finite generating family has positive joint spectral radius; for the whole class, the two generators have joint spectral radius at least 2^(-1/2). | kernel-checked; the constant by paper proof | `lean/DZTeardown/Counterexample.lean`, `CounterexampleExtras.lean`, paper Section 5 |
| A radical Banach algebra need not be finitely quasinilpotent, a problem recorded as open since 1994; a projective tensor product with a radical factor need not be radical. | kernel-checked except that the ideal is closed; resp. paper proof | paper Section 6 |
| The preprint's Corollary 1.2 has an invalid printed proof; the audit lists 44 findings, 4 of them major and none fatal. | review | [audit/REPORT.md](audit/REPORT.md), paper Table 1 |

Every claim, with its command, test and refutation condition: [CLAIMS.md](CLAIMS.md).

Axiom reports from the latest run (2026-12-09), copied from the logs without editing; the lines
starting with `#` name the log:

```text
# evidence/replay.log
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'DZTeardown.Replay.not_dalesZelazko' depends on axioms: [propext, Classical.choice, Quot.sound]
'DZTeardown.Replay.exists_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
# evidence/axioms.log (a selection)
'DZTeardown.exists_pos_forall_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
'DZTeardown.forall_exists_wordProduct_inv_pow_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'DZTeardown.finiteDimensional_of_fg_of_finitelyQuasinilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DZTeardown.dalesZelazko_of_finitelyQuasinilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'DZTeardown.Counterexample.not_finitelyQuasinilpotent_augIdeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DZTeardown.Counterexample.counterexample_satisfies_all_but_finite_quasinilpotence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## How it works

`lean/` is a Lake workspace pinned to Lean 4.33.1 and Mathlib `0df444a3` (the platform's pins).
`lean/Upstream/` and `lean/OMAStatements/` hold the upstream files verbatim, checked against
`evidence/upstream.sha256`; `lean/Audit/` holds the guards and axiom reports; `lean/DZTeardown/` is
our library. `audit/` is the referee report on the preprint with the raw reviewer outputs;
`paper/` is the write-up; `experiments/` holds numerical checks; `evidence/` holds the
logs every claim cites. Design decisions are recorded in [docs/adr/](docs/adr/); the other documents
are [docs/architecture.md](docs/architecture.md) (how the pieces fit), [docs/configuration.md](docs/configuration.md)
(pins, variables, resources), [docs/run-log.md](docs/run-log.md) (every recorded run),
[docs/threat-model.md](docs/threat-model.md), [docs/faq.md](docs/faq.md) and [docs/glossary.md](docs/glossary.md).

## Verification

`scripts/replay.sh` checks the upstream hashes, builds the statement and the proof, runs three
guards (the platform's own, one that writes the negated conjecture out in full, and one in witness
form) with their `#print axioms` reports, and replays the compiled module with `leanchecker`.
`scripts/check_axioms.sh` fails on any axiom other than the three standard ones; on a missing,
duplicate or unexpected report (each `#print axioms` line of the Audit files a log names must give
exactly one); on a Lean error line; and on `sorry`, `sorryAx`, `admit`, `native_decide`, `+native`,
`implemented_by`, `[extern`, the word `axiom`, `set_option` (pretty-printer options excepted),
`debug.skipKernelTC`, `unsafe`, `macro`, `syntax`, `elab`, `notation`, `initialize`, `run_cmd`,
`run_elab`, `run_meta` or `#eval` in our sources and in `lean/lakefile.toml`.
`just axioms` also replays each of our four modules with `leanchecker`, and
`scripts/check_statements.sh` compares the statements of all 41 reported declarations, printed with
their binder types, and the five definitions they use, printed with their bodies, with
`tests/golden/statements.txt` (180 lines); the two `Replay` guards are pinned by the SHA-256 of
`lean/Audit/Replay.lean` in `evidence/replay.log`.
`scripts/negative-tests.sh` checks that the checker rejects crafted bad inputs (26 checks; fixtures
in `tests/check_axioms/`, results in [evidence/negative-tests.log](evidence/negative-tests.log)).
`tests/test_*.sh` check the scripts themselves with fake `lean`, `lake` and `python` programs:
one Lake target per call, a changed or unrecorded upstream file, a missing hash list or a missing
prebuilt Mathlib stops the replay before any build, a failed build ends it, `scripts/dev.sh` picks
a Python with the pinned numpy, and a release whose push fails ends with status 1.
`scripts/mutation-tests.sh` breaks each of these safeguards (mutants S1 to S25), and each constant
the Python checks claim, two model functions, two safeguards of the Python tests and their seeding
(P1 to P9), in a temporary copy, and checks that a test fails
([evidence/mutation-tests.log](evidence/mutation-tests.log)).
On 2026-12-09, `bash scripts/dev.sh reproduce` from a clean `lean/.lake/build` passed every step twice
on the Windows 11 machine with commit `c923e3a`: from 05:09 to 05:37 UTC, while
[scripts/memory-sampler.ps1](scripts/memory-sampler.ps1) sampled every Lean process on the machine
(122 samples, never two at once; [evidence/memory-samples.log](evidence/memory-samples.log)), and
from 07:25 to 07:54 UTC, whose logs are the ones in `evidence/`. CI then ran the same checks on
GitHub's Ubuntu runner with commit `bce618b` and passed every step
([evidence/ci-linux-2026-12-09/](evidence/ci-linux-2026-12-09/), [docs/run-log.md](docs/run-log.md)).
Replications so far: [REPLICATION.md](REPLICATION.md#replication-log).

## Limitations

- Only the official Lean kernel has checked the proofs; no independent kernel (nanoda, lean4lean)
  has been run, and Mathlib was not re-checked with `leanchecker --fresh`.
- Tested on Windows 11 and, through CI, on GitHub's Ubuntu runner; an earlier `Dichotomy.lean` also
  under WSL by other AI sessions of the same owner; macOS untested. No outside person has replicated
  the build yet.
- The Python tests are finite numerical checks with five seeds. The checks of claims C8 to C10
  assert inequalities that hold for every subspace, so they check the code and the stated
  constants, not the claims; the claims rest on the paper proofs (see CLAIMS.md).
- "Teardown" means an audit and a replay, not a refutation: the audited main theorem stands.
- The audit and the paper were written by AI systems directed by the author and have not been
  refereed.

Details: [LIMITATIONS.md](LIMITATIONS.md).

## AI use

The Lean development, the audit and the paper were produced with substantial help from AI systems
(Anthropic Claude models), directed by the author, Alexander Stephen Donahue (conceptualization,
supervision, final responsibility). The AI systems drafted proofs, Lean code and text, searched and
read the literature, and reviewed one another's work (software, formal analysis, investigation,
writing). Every statement marked Lean was checked by the Lean kernel; everything else is a paper
proof reviewed by AI reviewers, not by a human referee.

## For AI agents

Read [AGENTS.md](AGENTS.md) first.

## Contributing, security and support

[CONTRIBUTING.md](CONTRIBUTING.md) · [SECURITY.md](SECURITY.md) · [SUPPORT.md](SUPPORT.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)

## Citation

[CITATION.cff](CITATION.cff). Archived on Zenodo: all versions
[doi:10.5281/zenodo.25012387](https://doi.org/10.5281/zenodo.25012387); version v0.1.1
[doi:10.5281/zenodo.25012388](https://doi.org/10.5281/zenodo.25012388). Software Heritage snapshot
of 2026-12-11 (main at v0.1.1): [swh:1:snp:4adb5a02623ce749e4725c46c7cdd758fcfd54d0](https://archive.softwareheritage.org/swh:1:snp:4adb5a02623ce749e4725c46c7cdd758fcfd54d0).

## License

Copyright 2026 Alexander Stephen Donahue, Independent Researcher
([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)).

- Code (the Lean sources written for this project, scripts, tests, workflows, Python files):
  MIT OR Apache-2.0, at your option ([LICENSE-MIT](LICENSE-MIT), [LICENSE](LICENSE)).
- Text, paper, documentation, audit notes and logs: CC BY 4.0 ([LICENSE-docs](LICENSE-docs)).
- Verbatim third-party files keep their own licences and terms:
  [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
