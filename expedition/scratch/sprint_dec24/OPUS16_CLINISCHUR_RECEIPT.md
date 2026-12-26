# CliniSchur shipment

- Public target `Foundation-0/math0` in `projects/clinischur/`

- Pull request https://github.com/Foundation-0/math0/pull/336

- Head `efa8581d686ffe48d3ae7ce58560cab1e316f193`

- Scope is a mathematical research prototype evaluated on synthetic cohorts only. No clinical validation or medical device status. Do not use for clinical diagnosis, triage, or treatment decisions.

## Verification

- CPU only with `CUDA_VISIBLE_DEVICES=""`. `-I -B`, `-I -O -B`, and `-I -B -W error` each passed 4,633 checks and 4,661 with `--sums`.

- All three shipped benchmark JSON files reproduced byte for byte. The source distribution and wheel built, and the installed wheel passed smoke tests for the three APIs.

- `sha256sum -c SHA256SUMS` verified all 21 listed files. The Apache-2.0 licence is included.

- `verify_apros_gate.py --dupes` exited 0 for the README and PR body before publication and after readback, with 0 errors and 0 warnings.

- The local checkout is clean and matches the pushed head. All three remote checks passed.

## Measured highlights

- Liquid biopsy, 40 runs and 16 assays. At 95% specificity, mean sensitivity was 0.675638 using whitening and 0.523612 with the unwhitened selector. Paired gain was 0.152025, with a 95% interval of [0.128374, 0.175676]. The median precision multiplier for a working reference's best partner was 1.744262.

- ICU, 10 runs. Adaptive testing averaged 316.9543 dollars and 76.1 minutes for the mean of the run medians, with accuracy 0.9615, miss rate 0.020709, false rule-in rate 0.045199, and unresolved share 0.0031. Fixed order measured 392.4875 dollars, 95.2 minutes on the same basis, and accuracy 0.9663.

- Grounding audit. All 403 intake-only scores passed the audit checks. Keeping both inputs attained the full 0.214861 nats with zero loss and an exact identity. Best possible error fell from 739/2500 to 5237/25000.
