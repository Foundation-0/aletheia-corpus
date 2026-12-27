Independent Linux x86-64 re-verification of `94cc130` in a throwaway clone, with `CUDA_VISIBLE_DEVICES=""` and `WEIGHTS=0`. `sha256sum -c SHA256SUMS` passes 14/14, and full `r4.sh` exits 0 with empty stderr; its stdout SHA-256 `c75d01e482eb8398f4facb48a0da7cfd6185e59cef27e13704aa2eba4b9b9afb` matches the PR body byte for byte.

The verifier exits 0 with zero stderr in all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, SHA-256 `d77dbbd48f8fba4bba3abee2532f12173509f37004b53a9121852596ec2826c8`, reporting 14/14 checks passed. `--fault-test` catches 25/25 in all three modes, stdout SHA-256 `fa9f18400ab85ce73476b2917260ac1d96db4f2b49848dee9cd02af1eea62366`.

A zero-shared-code script (stdlib `Fraction` and `int` only, nothing imported from `src/`) recomputed the committed CSV/JSON receipts directly: 37 of 39 checks pass. Confirmed from the receipts: exact dyadic L1 identities and `3/32` RNA drift on all 23 rows; E1 `23/23` and best-2-peel `23/23` over the `32768` Q15.16 boundary; E2 `7/23` on layers `1,3,6,8,10,13,36` only; E3 `0/23` with coarse max `10,900.05`.

Also confirmed: the `65504` FP16 boundary (`0x7bff`) and every gain cert (`2^p*B + 3/32 < 32768`, `2^p*||x||_inf <= 65504`) across all 120 rows; `2^10 = 1024` with sidecar bytes `256*3072*2 + 384`; FP16 smallbulk arm5a RMSE `5.78e-06-6.50e-06`; LUT4 e2e `159.0x-176.8x` (`0.483-0.534 -> 0.00299-0.00311`); energy `2.17x-2.47x` SoC, `2.03x-2.15x` PSVR; latency `2.30x-2.35x`; DRAM `3.93x-3.94x`.

Hardware-only on M1 Max ANE, not runnable on x86-64: the live silicon measurements themselves (the ANE statuses behind E1 `23/23` `+inf`, E2 `5` `+inf` / `2` `-inf` / `16` finite, E3 `23/23` finite `5,352-10,888`, the measured RMSE values, and the PHPC+PMVR/PSVR energy readings). The 37 checks confirm every committed number is arithmetically consistent with the receipts; the silicon runs need Apple hardware.

The PR body states absolute energy ranges `44.44-54.24 -> 20.34-21.80 mJ/layer` (PSVR `6.84-7.14 mJ`), but the committed receipts show medians `42.07-45.26 -> 18.32-19.39 mJ` SoC and LUT4 PSVR `6.43-7.04 mJ`. The ratios all reproduce from the receipts; only the body's absolute ranges disagree with the data. Which figures should the body carry?

Separately, the `46/46` sweep and `787/787` re-derivation counts appear only in the PR body; they come from the separate cross-family run against raw weights, which are not committed (`WEIGHTS=0`), so they cannot be confirmed from the receipts here.

Hygiene scan over all 17 changed files is clean: zero host paths, zero secrets, zero internal IDs, zero bare `assert` statements in the Python, zero CRLF, zero binaries.

Our Wave 6 cross-silicon targets are now live on Moissanite-Labs/kernels#52: Puli 1.5 Metal bit-slip with the 100-prompt parity gate, fused Metal `WD-CSD v6`, and Spark-X2.6-4B `IH-4` vs `LUT4`.

