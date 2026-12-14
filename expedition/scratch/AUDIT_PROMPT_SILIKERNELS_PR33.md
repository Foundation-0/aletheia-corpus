You are performing an independent, blinded read-only technical audit of a pull-request snapshot located in the current working directory.

Use parallel `read_file` calls (do NOT invoke any shell or write tools) to inspect all key files:
1. `studies/sm120_tubeguard_adaptive_nvfp4/README.md`
2. `studies/sm120_tubeguard_adaptive_nvfp4/verify/verify_sm120_tubeguard.py`
3. `studies/sm120_tubeguard_adaptive_nvfp4/tests/test_sm120_tubeguard_mutations.py`
4. `studies/sm120_tubeguard_adaptive_nvfp4/cuda/tubeguard_top2_bench.cu`
5. `studies/sm120_tubeguard_adaptive_nvfp4/cuda/adaptive_mcfwht_nvfp4_bench.cu`
6. `studies/sm120_tubeguard_adaptive_nvfp4/cuda/siliquant_bench/nvfp4_mcfwht_sm120.cu`
7. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/energy_summary.json`
8. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/adaptive_accuracy.json`
9. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/ncu_summary.json`
10. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/sass_summary.json`
11. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/tubeguard_verify.json`
12. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/adaptive_verify.json`
13. `studies/sm120_tubeguard_adaptive_nvfp4/receipts/siliquant_out/sm120_bench_receipt.json`
14. `.github/workflows/verify-sm120-tubeguard-adaptive-nvfp4.yml`

Audit rigorously against these criteria:
A. **Mathematical & Kernel Correctness**:
   - Check `k_tubeguard_top2_margin`, `k_tubeguard_top2_splitv`, `k_tubeguard_top2_splitv_merge`, and `k_tubeguard_unfused_pass1/pass2`: strict total ordering (NaN dominance + earliest-index tie break + signed-zero consistency), Wilkinson margin (`z1 - z2`), `tube_ratio = (z1 - z2) / rho_quant`, fail-closed escalation on `rho_quant <= 0` or non-finite inputs, zero shared-memory race conditions, zero uninitialized memory reads.
   - Check `k_adaptive_mcfwht_nvfp4`: division-free crest gate (`2 * c_amax^2 > c_ss && 48 * mu^2 < c_ss`), exact 1-bit per-16-block metadata packing via `__ballot_sync`, scale quantization (`UE4M3`) and `E2M1` conversion, register-only warp FWHT-16 (zero SMEM, zero bank conflicts, exact bit-reversal / butterfly pairings), exact decode parity between bypass=1 and bypass=0 paths.
   - Check Study 3 `nvfp4_mcfwht_sm120.cu` and the `<cuda_fp4.h>` conversion fix.
B. **Receipt & Claim Fidelity**:
   - Cross-check EVERY numerical claim, table entry, percentage, speedup, register count, spill count, DRAM SOL%, NVML power/energy value, and disclaimer in `README.md` directly against the JSON receipts (`energy_summary.json`, `adaptive_accuracy.json`, `ncu_summary.json`, `sass_summary.json`, `tubeguard_verify.json`, `adaptive_verify.json`, `siliquant_out/sm120_bench_receipt.json`). Flag any rounding mismatch, stale figure, overclaim, or missing caveat.
C. **Verifier & Mutation Non-Vacuity**:
   - Check `verify_sm120_tubeguard.py` and `test_sm120_tubeguard_mutations.py`: confirm zero bare `assert`s, zero vacuous mutations, independent reference oracles, and genuine tamper-refusal checks.
D. **Public Repository Hygiene & Workflow Security**:
   - Confirm zero host home paths, zero secrets/tokens, zero internal tracking tags, clean pinned GitHub Action SHAs with minimal `contents: read` permissions, and clean SPDX headers.

Output a structured audit report ending with an explicit verdict line:
`VERDICT: PASS` or `VERDICT: FAIL`
followed by categorized findings (`BLOCKERS`, `MINORS`, `VERIFIED_CHECKS`) citing exact `file:line` locations.
