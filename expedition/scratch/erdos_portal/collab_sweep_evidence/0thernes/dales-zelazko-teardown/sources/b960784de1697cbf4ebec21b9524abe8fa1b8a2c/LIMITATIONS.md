# Limitations

What this repository does not show, where it has not been run, and how to read its words. The
paper's Section 10 states the mathematical limitations; this file is the working list. Each item
names the evidence it rests on.

## Not tested

- **No independent kernel.** Every kernel acceptance of the upstream proof and of our Lean files
  used the official Lean 4.33.1 kernel, at compilation and again in `leanchecker` (on the upstream
  module, and since 2026-12-09 on each of our four modules). No checker built on a `lean4export`
  dump (nanoda, lean4lean) has been run (audit finding T01); downloading one needs the owner's
  approval.
- **Mathlib was not re-checked.** `leanchecker` was run in its default mode, which replays the
  declarations of the named module on top of the compiled Mathlib; it was not run with `--fresh`.
  The Mathlib build is the prebuilt cache for commit `0df444a3`.
- **Newer checking tools were not used.** `lake check --paranoid` and comparator-style checks
  need Lean 4.35.0 or later; the pin is v4.33.1, the platform's toolchain
  ([ADR 0002](docs/adr/0002-verbatim-upstream-and-pinned-toolchain.md)). The pinned version lacks
  three runtime fixes of v4.34.1 (audit finding T02).
- **No outside person has replicated the build.** The Linux evidence is CI on GitHub's runner,
  which runs this repository's own scripts ([evidence/ci-linux-2026-12-09/](evidence/ci-linux-2026-12-09/)),
  and replays by other AI sessions of the same owner under WSL on the same computer
  ([evidence/same-owner-replays/](evidence/same-owner-replays/README.md)). No replication by another
  person is recorded yet ([REPLICATION.md](REPLICATION.md)).
- **Statement fidelity is a reading, not a proof.** That the formal statement says what Dales and
  Żelazko conjectured was checked by AI reviewers against the paper and the Mathlib definitions
  (paper Section 8, audit finding P01), not by a machine.
- **Paper proofs only.** The constant 2^(-1/2) of the paper's Theorem 5.2, Proposition 4.1 (and
  with it the finite generation of the radical in Theorem 4.2), the classical implication
  (a)⇒(b) of Theorem 4.2, Remarks 3.11 and 5.4 (uniform topological nilness, which rests on
  reading the structure of the upstream proof) and the tensor-product argument of Section 6 are
  not formalized. Table 2 of the paper lists what is.
- **The certified algebra is the Lean file's.** The kernel certifies `WeightedAlg dzData`, whose
  stage parameters differ from the ones printed in the preprint (audit finding C01). Our Lean
  results are about that algebra.
- **The audit is AI review.** The findings in [audit/REPORT.md](audit/REPORT.md) come from AI
  reviewers and AI skeptics; none has been checked by a human referee.

## Platforms

| Platform | Status | Evidence |
|---|---|---|
| Windows 11, x86-64 (Git Bash) | Tested: upstream replay, our Lean development, Python checks, script and mutation tests, paper build | [evidence/replay.log](evidence/replay.log), [evidence/axioms.log](evidence/axioms.log), [evidence/experiments.log](evidence/experiments.log), [evidence/shared-workspace-runs/](evidence/shared-workspace-runs/), [evidence/paper-build.log](evidence/paper-build.log) |
| Linux (GitHub's Ubuntu runner, CI) | Tested on 2026-12-09 at commit `bce618b`: upstream replay, our Lean development with `leanchecker`, axiom and statement checks, Python checks, script, negative and mutation tests; not the paper build | [evidence/ci-linux-2026-12-09/](evidence/ci-linux-2026-12-09/) |
| Linux (Ubuntu under WSL on the same computer) | Upstream replay and an earlier `Dichotomy.lean` (commit `3a0d729`) compiled and re-checked by other AI sessions of the same owner | [evidence/same-owner-replays/](evidence/same-owner-replays/README.md) |
| macOS | Not tested | none |

## Sample sizes and statistics

The Lean results are proofs, not samples. The Python tests in [experiments/](experiments/) are
numerical checks on finite models: five seeds (11, 23, 37, 41, 59), window-constraint models with
block length 2 and constraint dimension 3 (every fiber nonzero, as a graded Hilbert datum
requires), degrees up to 9 (vectors of length 512) in floating point with tolerances between
1e-12 and 1e-7, one rational model up to degree 6 in exact arithmetic, and one deliberately broken
family as a control. The checks of claims C8 to C10 assert inequalities that hold for every
subspace (the diagonal of a projector sums to its rank and lies in [0, 1]; Cauchy-Schwarz), so
they cannot refute those claims: they check the stated constants and the model code, which
`scripts/mutation-tests.sh` shows they do. The claims rest on the paper proofs. No statistics are
computed, and none are needed for the claims made.

## Literal versus metaphor

| Wording used | Literal meaning |
|---|---|
| "teardown" | An audit of the preprint and of its Lean file plus a kernel replay. It found no error in the main theorem. |
| "disproof", "counterexample" | The upstream theorem `OMA.disproof` proves the negation of the formal statement `OMA.S_dales_zelazko_conjecture.main`; its witness is the Banach algebra `WeightedAlg dzData`. That the formal statement matches the published conjecture was reviewed, not machine-checked. |
| "proof", "proved" | Either a Lean theorem accepted by the kernel (marked Lean in the paper, listed in Table 2) or a paper proof; [CLAIMS.md](CLAIMS.md) gives the level of every claim. |
| "machine-checked", "kernel-checked" | Accepted by the Lean 4.33.1 kernel with Mathlib `0df444a3`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`. |
| "independent" | Used only when quoting the preprint. Our replays are by CI or by other AI sessions of the same owner, and our reviewers are AI sessions; none of them is independent of the owner. |
| "the conjecture holds" (Theorem B) | It holds in the classes of algebras stated there; the conjecture in general is false. |

## Known bugs

None recorded.

## Corrections to past claims

Releases v0.1.0 and v0.1.1 were made on 2026-12-09. Corrections made since v0.1.1 are listed in
[CHANGELOG.md](CHANGELOG.md) under Unreleased: among them the Linux statements (an earlier
`Dichotomy.lean` was compiled under WSL; the current code was compiled on Linux by CI), the word
"independent" for same-owner replays and AI reviewers, and the "exactly" of the purpose line, which
claimed more than Theorem B formalizes. Claims corrected before the first release are recorded under
its heading (Changed and Fixed): for example docstrings that said
"codimension one", Python checks once called falsification tests, ADR 0001 once marked accepted,
and a paper remark that cited Dixon and Müller (1992) at second hand. Corrections made after a
release will be listed here and in the CHANGELOG.
