# A folded seam for progression-free sets of integers

**Reproducibility package · v1.0.2 · Alexander Stephen Donahue**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25839668.svg)](https://doi.org/10.5281/zenodo.25839668)

**Cite:** Donahue, Alexander Stephen (2026). *A folded seam for progression-free sets of integers: exact certificate and scoped Lean checks* (v1.0.2). Zenodo. https://doi.org/10.5281/zenodo.25839668. Concept DOI for all versions: https://doi.org/10.5281/zenodo.25839667.

The accompanying unrefereed computer-assisted argument constructs a subset of
[1,N] of size at least N · 2^(−2.5049 √(log₂ N)) containing no nonconstant
three-term arithmetic progression, for every sufficiently large integer N.
This is an **upper** bound on the binary Behrend coefficient C₄c. It is not an
optimality claim, a solution of Erdős #142, or a claim of end-to-end formalization.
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

## Replay the scoped Lean checks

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
