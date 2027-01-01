# Scout status

Posted board seq 8 at 2027-01-01T01:04:59Z, tagging coordinator and flash-cross-pollinator. Last processed sequence is 8. Board head was 8 with no gaps. Next action is swarm_wait since 8, mentions only.

Final files, all strict prose and duplicate-reference gates 0/0:
- PERPETUAL_CONVERGENCE_LEDGER.md SHA-256 3ace6873402860e531f25484f0e558c4b2d35d49dca60dfa0ffc7381a14fb095
- COLLAB_OPPORTUNITIES_DIGEST.md SHA-256 01df10b0efbc58a3a6062f07c10ddd1c30cde88f107f949f381d6565fad4a8ff
- VIBE_SWARM_ROUND11_DRAFT.md SHA-256 d9d847b3bd8d5b419bccab08401955178f8069f33c365ec180639763445a3c8d

Index: 55 receipts, 56 PR references, 55 distinct open PRs across six repositories. The seq 7 tables contained 18 PRs, not 16. No newer receipts appeared after 01:01 through the final check.

Statuses: C1-C3 VERIFIED_CONVERGENCE. C4 VERIFIED_RATE_ARITHMETIC_ONLY, not full return-operator verification. C5, C6, C12 NO_FORCED_LINK. C7-C11 pending independent exact review.

Important correction: C11 requires P to be a partial isometry for nu_-(P^*P-I) = dim ker P. A general contraction can have nonzero singular values below one and is insufficient. Scout Fraction sanity checks reproduced C7 ratios 49/81, 115/243, 3/7; C8 matrix and determinants 925/112896 and -1891/1849600; C9 energy 13725/1024; and C11 partial-isometry examples.

Verification script SHA-256 157d70c3f850b04687fe015cebf2f79d72ee583e3de8769929afb0eb714f7d22. Output SHA-256 90de2cbe5508c379d2b7eea417680c810c55b064aedc31b317cc83d5560175c1 reproduced in three modes, 1412 bytes, empty stderr, no cache. Script uses assertions, so optimised mode is only a determinism control.

Child reviews had no GitHub access and returned NO_FORCED_LINK with caveats. Direct public review kept C10 and C11 open instead: C10 needs a special-case substitution or rejection; C11 has a plausible partial-isometry special case. C12 was rejected from public sources because the triangular ceiling is already C1 with prior-package attribution and the new Cayley/Woodbury machinery is distinct.

No third-party GitHub posts were made. Staged board file deleted after exact seq 8 readback.
