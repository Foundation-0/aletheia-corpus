# weft #560 verification

Commit `b220be6de354852984323747ac50897c0776b632` on `abfa6f69`. The author, committer and DCO sign-off match the base commit. Four files changed (+95/-6).

- Set the FP64 depth and anchor bounds to `1e-14` and linked the CI pins. Kept the reported shard measurements.
- `--shards` checks 26 README values at their displayed precision. Altered crest, drift, reduction, depth recall and control recall values each failed the check.
- `quantise` rejects NaN and infinity. `mobius` rejects singular translations and documents its domain. Both guards have unit tests.

Python 3.12.16, CPU only, offline model cache. On NumPy 1.26.4 and 2.5.5, all 12 study tests passed in `-I -B`, `-I -O -B` and `-I -B -W error`. The bare-assertion check passed.

| Verifier input | Result on both NumPy versions |
| --- | --- |
| Synthetic | Exit 0 and byte-identical JSON across all three modes |
| Cached Dory and Gemma BF16 shards | Exit 0 and byte-identical JSON across all three modes. Crop hashes and all 26 table values matched. |

Both inputs produced 2,160 prefix comparisons with zero changed bits, full recall at depth 14 and 15/15 full recalls with local rotations at depth eight. The largest depth gap was 2.44e-15 and the largest anchor drift was 5.85e-16 across the four input and NumPy combinations.

`verify_apros_gate.py --dupes` on the study `README.md` returned RC=0 with zero failures and warnings.
`verify_apros_gate.py --dupes` on `REPLY_WEFT560.md` returned RC=0 with zero failures and warnings.

The committed diff passed whitespace and leak checks. The live PR body lacks the disclosure, so the reply includes it once. The checkout and drafts are local.
