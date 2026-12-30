# ProjectDXAI/math PR prep

Base `606354db541ace136a7a037a8bf54792108f9d57`
Touched files are `.github/workflows/verify.yml`, `CITATION.cff`, `README.md`, `proof-guide.md`, `verifiers/offdiagonal_matroid_4kernel_receipt.json`, `verifiers/run_all.py`, `verifiers/verify_offdiagonal_matroid_4kernel.py`.

- patch.diff SHA-256 `86464376b868e02a106f97f6113a1b341c6ae214b673544c434f381cca064379`
- pr_body.md SHA-256 `2b6def66b22168e3624f1202fb316c7fd0f3012264901a97556fd7ec460e84be`

```text
=== PAPER XL VERIFIER PASS (failures=0, total_int_checks=1359330, 3.105s) ===
  Audit 1: exh_def21_r1_3=57717, tail=100000, slope=252080, lift=176040, full8D=178801, exh_sd_r1_20=36600, fails=0
  Audit 2: all_s_ed=96842, small_s=86327, low_hF=100000, 6xz_2XZ=100000, m0_100pct=94923, fails=0
  Audit 3: cubic56=80000, wA_max=-325820, wB_max=-23104000, wC_max=-22190500, fails=0
  Audit 4: matroids=120, inst=360, low_g=360, high_g=0, fails=0
Audited 24 leaf modules (3371 active LOC, max=223 <= 250), 18 exported theorems
NDJSON exported: 4575021 bytes, exported_axioms=[]
=== PAPER XL OFF-DIAGONAL FILTRATION 4-KERNEL + LAKE VERIFICATION PASS (18/18 thms, 24 leaf files max 223 active LOC, axioms=[], 4575021 B, 5/5 faults, 26.565s) ===
```

Runner compilation, workflow YAML, and static runner inspection passed.
Forward and reverse apply checks exited 0. The patch uses a reversible Git binary delta for the receipt, so the removed host path is absent from the patch text.
Generated receipt and patch scans passed. apros 0/0 (0 failures, 0 warnings).
Temporary work copy removed. All work stayed local.

READY_FOR_BLINDED_AUDIT
