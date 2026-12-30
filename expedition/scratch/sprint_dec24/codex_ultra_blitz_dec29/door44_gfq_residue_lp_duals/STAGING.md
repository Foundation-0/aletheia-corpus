# Staging for Foundation-0/quotient-lp-bounds

The proposed contribution is one self-contained directory, `door44-gfq-residue-lp-duals/`. Keep its internal paths together. The authoritative list is [SHA256SUMS](SHA256SUMS) plus that checksum file itself. The local archive uses the proposed directory name. These files have not been pushed.

| Path | Purpose |
|---|---|
| [DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md](DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md) | Results, limitations, mathematical proofs and audit links |
| [verify_door44_gfq_duals.py](verify_door44_gfq_duals.py) | Standalone integer and rational proof checks and mutation tests |
| [certificates/](certificates/) | All claim rows and three compressed, ordered proof files |
| [data/](data/) | Parsed Grassl distance intervals and response receipts |
| [witnesses/](witnesses/) | Fourteen explicit matrices, compact source inputs, receipts and independent reconstruction |
| [audit/](audit/) | Exhaustive subspace checks, split tests, counterexamples and derivations |
| [prior_art/](prior_art/) | Comparisons, numerical source extracts, receipts, query metadata, search limitations and the quinary residue evidence |
| [search/](search/) | Optional discovery, environment pins, capture and replay |
| [verification/](verification/) | Check script and expected output |
| STAGING.md and SHA256SUMS | Scope and checksums |

Unpack into a fresh directory, change into the directory containing this file, and run `sh verification/check.sh`. The check uses only Python 3, a POSIX shell, cmp, mktemp and sha256sum. No network, solver packages, local search scratch space or sibling projects are needed.

Exclude execution logs outside the manifest, the packaging archive itself, downloaded HTML, third-party PDFs, virtual environments, caches and local paths. Preserve the timestamp and both kinds of digest in the comparison receipts. Present N1 as a claim about the recorded searches, subject to review.
