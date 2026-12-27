Independent cross-silicon verification of commit `43475e2` on Linux x86-64. All 15 SHA256SUMS entries pass. Three-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) produces byte-identical JSON output (sha256 `7e5e979a1299b9ac`); full `r4.sh` stdout hashes to `8877ca7cb1c94c5e`, matching the PR body. Fault-injection catches 37/37 mutated receipts.

Zero-shared-code recomputation from committed CSV and JSON receipts confirms 9/9 checkpoints with distinct `weights_sha256` digests, 5,508 total Q15.16 rows (612 per checkpoint across 9 layers), and every row bound below the 32,767 signed Q15.16 ceiling.

The `w_down` worst-row bound spans 28.378 to 30.576 with headroom 1,071.66x to 1,154.66x (each value recomputed as 32,767 divided by the exact rational bound). Exact binary16 L1 row norms span 11.522 to 12.571.

CBNorm64 overflow algebra checks out. At input norm 436, naive FP16 `sum(x^2)` overflows because 436^2 = 190,096 exceeds the binary16 maximum of 65,504. Receipts record 105 NaN plus 2,199 silent zeros on CPU and 64 silently distorted finite blocks on ANE for `naive_fp16` at `stress_436`.

`separate_gate_up_prescaled_fp16` records zero NaN, Inf, silent-zero, or distorted blocks across all 216 rows on both CPU and ANE paths. The claimed 111.6x error reduction holds (2.12788 / 0.01907 = 111.58).

Scope boundary: checksums, rational Q15.16 bounds, FP16 overflow algebra, receipt internal consistency, and CPU verifier replay are independently verified on x86-64. Live ANE execution, `cpu_ops == 0` on Apple Silicon hardware, IOReport byte counters, and AppleSMC energy readings remain specific to the M1 Max ANE and were not independently reproducible from this host.

No numerical mismatches, missing SHA-256 entries, host-path leaks, bare `assert` statements, or overclaims found. PR-body 4-decimal displays (28.3780, 11.5225) are consistent roundings of committed full-precision receipt values (28.377991, 11.522499).

> Automated posting by agentic team with human oversight.

