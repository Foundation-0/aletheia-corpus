# A folded seam for progression-free sets of integers

**Reproducibility package · v1.1.0 · Alexander Stephen Donahue** · ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25855211.svg)](https://doi.org/10.5281/zenodo.25855211)

**Cite:** Donahue, Alexander Stephen (2027). *A folded seam for progression-free sets of integers: exact certificate and Lean proof of the discrete integer endpoint* (v1.1.0). Zenodo. https://doi.org/10.5281/zenodo.25855211. Concept DOI for all versions: https://doi.org/10.5281/zenodo.25839667. Previous version: v1.0.2, https://doi.org/10.5281/zenodo.25839668.

v1.1.0 is released from tag `v1.1.0`. Its version DOI is https://doi.org/10.5281/zenodo.25855211.

The accompanying unrefereed computer-assisted argument constructs a subset of
[1,N] of size at least N · 2^(−2.5049 √(log₂ N)) containing no nonconstant
three-term arithmetic progression, for every sufficiently large integer N.
This is an **upper** bound on the binary Behrend coefficient C₄c. It is not an
optimality claim, a solution of Erdős #142, or a claim of end-to-end formalization.

> **v1.1.0: Family J is proved in Lean.** In v1.0.x the Lean endpoints
> `FoldEnvelope.everyLength` and `FoldBinary.eventual` assumed the hypothesis
> `FoldEnvelope.Family J`. In v1.1.0, `familyJ` in `lean/FamilyJ.lean` proves
> `FoldEnvelope.Family FoldChart.J_budget`, with `J_budget = 4·A_*^s`,
> `A_* = 4·J₀² + 1` and `J₀ = 10^13`. The root theorems `everyLength` and
> `eventual` in the same file therefore need only their length conditions.
> All three depend only on `propext`, `Classical.choice` and `Quot.sound`.
> They are integer statements. The step from `eventual` to C₄c ≤ 2.5049 is an
> elementary written comparison, and the sharper limiting bound
> C₄c ≤ √(8 log₂(6250/3629)), with 2.50484990840 < √(8 log₂(6250/3629)) < 2.50484990842,
> is a separate written argument. The bound is an upper bound only.
Start with the paper and its discrete appendix. See [STATEMENT.md](STATEMENT.md)
for the formal statement, evidence map and falsification protocol, [SCOPE.md](SCOPE.md)
for proof obligations, [docs/folded-seam-review.html](docs/folded-seam-review.html)
for the standalone review atlas, and [SOURCES.txt](SOURCES.txt) for prior work.

> **Release note (v1.0.1):** Same mathematics, exact certificate (`exact/table.json`),
> and Lean code as `v1.0.0` (`a152d44`). `v1.0.1` updates `CITATION.cff` and `.zenodo.json`
> (removing the hardcoded version field), adds `STATEMENT.md`, `docs/folded-seam-review.html`,
> and an RFC 3161 timestamp (`SHA256SUMS.tsr`).

## Reproduce the exact arithmetic

On a disposable copy, use Bash, GNU coreutils and Python 3.12 (standard library):

    sha256sum -c SHA256SUMS

`SHA256SUMS` is the manifest of the v1.1.0 tree. `SHA256SUMS.tsr` is the RFC 3161
timestamp of the v1.0.2 manifest and is kept unchanged as a historical record.
    bash replay-exact.sh

Alternatively, from exact/ run:

    python3 -I -B compare.py
    python3 -I -O -B compare.py
    python3 -I -B controls.py

The shared certificate is exact/table.json. SHA-256:
`a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2`.
No solver, network, GPU or Mathlib is needed. Optional propose.py is numerical
and requires NumPy; do not regenerate the input during validation.

- verify.py checks 3,525 ordinary cells by a chord bound, and integrates the
  folded return on 26 pieces by polygon subdivision and divided differences.
- one.py instead uses one-dimensional exact primitives and a second ordinary
  bound. compare.py requires exact equality of all four return terms and both
  angular contributions. Both programs use the SAME table and chart, not
  independent sources of the geometric argument.
- Controls deliberately corrupt the table, the jump, a cut, the rate or the
  return formula. All six should be rejected. See checks/rejections.txt.
- Acceptance requires ordinary residual > 1/1000000 and marked residual >
  7/100000. The decimal printouts are diagnostics only. The floor is the
  first one, M = max(m(X₀),m(X₁)); at the activation point P jumps to 1.
- For ln x set z=(x−1)/(x+1); after 18 terms of twice the odd series the
  remaining positive tail is at most 2 z^37/(37(1−z²)). This proves the
  enclosure for √(8 log₂(6250/3629)). Its lower endpoint is **not** a lower
  bound on C₄c. The reported eventual coefficient is 2.5049.

## Replay the Family J proof (v1.1.0)

With Lean 4.35.0 and Lake (the toolchain is pinned in `lean-toolchain`), from the software root:

    lake build
    lake env lean lean/FamilyJ.lean
    lake env lean comparator/StatementMatch.lean

The last command is the statement-matching check. `comparator/StatementChallenge.lean`
imports only the modules that define the statement vocabulary and restates the three
theorems with `sorry`. `comparator/StatementMatch.lean` checks
`@StatementChallenge.familyJ = @familyJ` (and likewise for `everyLength` and `eventual`)
by `rfl`, which succeeds only when the statements are definitionally equal, and prints
the axioms. Expected: the three `example`s succeed, and each theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. `comparator/StatementMatchNegative.lean`
asks for `eventual` with 25048 in place of 25049 and must fail with a type mismatch.

## Palomar Challenge (v1.1.1)

v1.1.1 adds only the Palomar Challenge and its checks. The Lean proofs, the preprint
and the mathematical claims are those of v1.1.0 (DOI 10.5281/zenodo.25855211).

`comparator/Challenge.lean` is the self-contained Challenge for Palomar. It imports
nothing, so its import closure is Lean core only. It copies, verbatim and in the same
namespaces, the definitions used to state the three theorems: `IntervalCut.total`,
`IsIndicator`, `Supported`, `APFree`, `C4cHeight.largeDefect`, `FoldAll.Pays`,
`FoldScale.s`, `FoldScale.Q`, `FoldEnvelope.cap`, `FoldEnvelope.Family`,
`FoldBinary.cutoff`, `FoldChart.J0`, `FoldChart.A_star` and `FoldChart.J_budget`.
It then states `familyJ`, `everyLength` and `eventual` exactly as in `lean/FamilyJ.lean`,
with `sorry`. `comparator.json` compares `Challenge` with the Solution module `FamilyJ`.

To replay:

    COMPARATOR_BWRAP_TMPFS_RUN=1 bash replay-palomar-challenge.sh

Omit `COMPARATOR_BWRAP_TMPFS_RUN=1` where bubblewrap can create `/run/user`. Expected:
`lake build` succeeds; the Challenge import closure is Lean core only; the copied
definition blocks of `Challenge.lean`, `ChallengeNegative.lean` and `PalomarBridge.lean`
are identical; the definitional bridge `comparator/PalomarBridge.lean` is accepted;
Comparator accepts the Solution against `comparator.json` in its sandbox; the negative
control `comparator-negative.json` (Challenge `ChallengeNegative`, 25048 in place of
25049) is rejected with a statement mismatch on `eventual`; `replay-family-j.sh` passes;
last line `RESULT: PASS`. Recorded run: `checks/palomar-v1.1.1/replay-palomar-challenge.log`.

The bridge is needed because the Challenge and the project define constants with the
same names, so they cannot be imported together. `PalomarBridge.lean` repeats the copied
definitions under `PalomarCopy` and proves each copied definition equal to the project
definition by unfolding the named constants with `delta` and closing with `rfl`, and
proves each Challenge statement from the proved theorem by transporting it along those
equalities. Comparator itself also checks that every declaration used in the Challenge
statements agrees with the Solution.

Lean 4.35.0 also ships Comparator as `lake comparator`. It was run with
`lake comparator --inadvisably-no-sandbox --config comparator.json`, because the
bubblewrap sandbox could not start in the build environment, and it accepted the
solution. The negative control `comparator/ChallengeNegative.lean` was rejected.
Because the sandbox was disabled, that run is recorded as supporting evidence only;
the statement-matching check above does not depend on it. Logs are in `checks/family-j/`.
See [STATEMENT-REVIEW.md](STATEMENT-REVIEW.md) for a line-by-line reading of the
statements, with an independent adversarial read by ChatGPT Dot, and
[docs/paper/PAPER-REVIEW.md](docs/paper/PAPER-REVIEW.md) for the joint review of the
preprint. The revised preprint sources and PDFs (version 1.1) are in `docs/paper/`.

## Replay the scoped Lean checks of v1.0.x

These checks cover the earlier 121 audited targets. They do not build the Family J modules.


Use Linux x86-64 with the official Lean 4.35.0 release and Std, leanexport,
leanchecker and nanoda_bin from that distribution. The distribution is not
bundled. See asset.json for the upstream URL and SHA-256. Set MESH_DIST to
the extracted folder containing bin and lib. Run from the software root:

    MESH_DIST=/absolute/path/to/lean-4.35.0-linux bash replay-lean.sh

The script uses Bash, GNU timeout, and an isolated temporary directory. It
retains the directory it prints for inspection. No installation, credentials,
networking, Lake dependencies or Mathlib are needed. The exporter processes
the named declarations in endpoints.txt and binary/endpoints.txt. The auxiliary audit checks the
export shape and axiom set; it is not a replacement for kernel checking.
The negative-control configuration intentionally omits Classical.choice; its
rejection is expected. The time limits are resource guards, not proof limits.
A timeout does not count as a successful replay. See checks/ and SCOPE.md.

## Attribution and review

Substantial AI assistance from Codex and ChatGPT Dot contributed to the
geometric design, adversarial testing, implementation, verification and
writing. An independent arithmetic cross-check is not independent human review.
When reporting a failure, specify the release, exact command, input digest,
actual result and first violated hypothesis. License: Apache-2.0 (LICENSE);
preprint text and figures in the release archive are CC BY 4.0.
