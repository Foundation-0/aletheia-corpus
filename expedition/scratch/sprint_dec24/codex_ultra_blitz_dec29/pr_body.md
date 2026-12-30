## What this adds

New study `studies/grothendieck-kg3-werner-threshold/`: an exact-integer certificate study for the two-qubit Werner visibility v_c = 1/K_G(3), the real Grothendieck constant of order 3.

- Primary verifier: v_c >= 13839711/20000000 = 0.69198555, so K_G(3) <= 20000000/13839711 < 1.4451168815.
- Independent verifier (zero shared code, same 46-curve certificate): v_c > 0.69198566317002088, so K_G(3) < 1.4451166451.
- Best prior art found in a date-limited search as of 2026-12-30 (December 2026 preprints, not peer reviewed): v_c > 0.69198527604950, K_G(3) < 1.445117453523. Margins: +2.7395e-7 (primary) and +3.8712e-7 (independent) on v_c; the K_G(3) upper bound drops by 5.721e-7 and 8.0846e-7.
- The open window is narrowed to v_c in [0.6919856631, 0.691999), that is K_G(3) in (1.44508879, 1.4451166451).

## Verification evidence

- Primary verifier run three times (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, empty stderr, byte-identical stdout, saved as `verify_stdout.txt`.
- Independent verifier run twice from scratch (`-I -B -W error` and `-I -O -B`, full rebuild of all intermediates): exit 0, empty stderr, byte-identical stdout, saved as `independent_stdout.txt`; a run leaves the working tree clean.
- Mutation audit: 148 of 148 mutants killed, 0 survivors, saved as `audit_stdout.txt`. The baseline functional is recomputed end-to-end on every run with no cache; the 20 curve-coefficient mutants are subsampled low-degree controls (degrees n <= 21, every 8th node), not end-to-end reruns, and are labelled as such.
- `SHA256SUMS` covers every file in the study directory except itself; `sha256sum -c SHA256SUMS` passes.
- Both verifiers use only the Python standard library, CPU only, 4 worker processes; no proof assistant was used.

## Hardening applied in this PR

A separate independent review pass raised 11 findings (F1 to F11); all are fixed here. The omitted numerical derivations (signed inter-lane carries, derivative normalization, speed mass versus rounded mass, recurrence slot capacity, the 90-bit conversion envelope) are now in `REPORT.md`. The verifier parses JSON with duplicate-key rejection and integer-only leaves, and validates level membership, exact list lengths, positive denominators and the proved input envelopes before computing. All displayed upper bounds use directed-ceiling decimals. The trigonometric table error bound is the rigorous <= 2^-63. The endpoint separation 1-|t| > 3.6219e-10 is enforced at runtime on 90-bit nodes, `deposit` rejects out-of-range biased arguments and bin indices, and the exact rounded-bin cuts are stated. The boundary sign convention and orientation are stated in Lemma 4, and Lemma 5 now carries the precise Riesz interval, the centered cosine comparison and the separate cross-product supremum. Both verifiers check little-endian order and native type sizes at startup with zero bare asserts. Report name and lemma cross-references are fixed, the gzip and decompressed JSON SHA-256 are labelled separately, and `SHA256SUMS` is complete. Prior-art citations are corrected: the pinned band manuscript for the paired record decimals, equation (5) of Hexagon 2612.08251 v1 for the visibility interval, Porto, Designolle and Quintino (arXiv:2612.28059) directly for the strict K_G(3) < 1.44705, and the author order Márton, Bene, Diviánszky, Vértesi for arXiv:2611.22893.

Repro commands and the full write-up are in `studies/grothendieck-kg3-werner-threshold/README.md` and `REPORT.md`.

Posted via an automated research workflow on behalf of ahrazzle.
