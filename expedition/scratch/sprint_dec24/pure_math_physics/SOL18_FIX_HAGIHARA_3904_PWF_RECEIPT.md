# Hagihara positivity audit receipt

Closed all eight findings, three P1 and five P2.

| Finding | Fix |
| --- | --- |
| P1-1 | Both verifiers expand the scaled contour expression and reduce the square of the imaginary coordinate. The oracle derives the radial slope in cosine by a finite difference and evaluates the endpoint value and derivative at one. Both derive the branch order from the degree used to reverse the numerator. |
| P1-2 | Source changes and certificate edits have separate counts. The two replacement mutants change the quadratic term of the Laurent polynomial and the unit-circle reciprocal. Both verifiers reject them at the derived real and imaginary contour checks. |
| P1-3 | The manuscript quotes archived Lemma L5 and the dominance sentence from Theorem C verbatim, identifies the archive by SHA-256, and cites the merged continuation and modulus wording at a pinned commit. |
| P2-1 | The primary sums adjacent binomial terms. The oracle extracts the diagonal coefficient using a recurrence derived by differentiating the cubic power. Both compare the exact values at indices 7, 8 and 19 to their coefficient rows. |
| P2-2 | The runner checks each root path component with `os.lstat` before resolution. Probes cover a symlinked root, a symlinked ancestor, and CRLF tampering. |
| P2-3 | The suite injects `OSError` in each verifier alongside the five other exception types. |
| P2-4 | The runner drops the internal tracking vocabulary and split tokens. The README explains R4. |
| P2-5 | The manuscript distinguishes the contour residual, chart denominator, Taylor increment, cubic coefficients and comparison cube root. |

| Verification | Result |
| --- | --- |
| Fresh seal and parity | `--write` exited 0. Checks with `-I -B`, `-I -O -B` and `-I -B -W error` exited 0 with empty stderr and zero inventory, mtime or hash changes. The runner's byte-identical stdout SHA-256 is `ac83c686c41ed4f8da2823fff7af1445b95b5edbe09e2ec27b29bca6154009f8`. |
| Mutations | `semantic_mutants=28` with 28 killed per verifier. `certificate_mutants=12` with 12 refusals per verifier. All 12 crash controls passed. `crash_as_kill=0` across mutations and controls. Mutation trials had zero crashes and zero survivors. |
| Paths and permissions | Relative `--root` passed on the `0444` files and `0555` directory and left the snapshot unchanged. Root and ancestor symlinks exited 2. The read-only copy was removed. |
| Manifest and bytecode | `sha256sum -c SHA256SUMS.txt` verified 8/8 files and exact coverage. `PYCACHE=0`. |
| Prose | Strict apros with duplicate checks reported 0 failures and 0 warnings for both bundle Markdown files. |
