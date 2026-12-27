`Moissanite-Labs/kernels#59`, `Foundation-0/silic0n#13`, and `Moissanite-Labs/holosphere#31` R2 (`7d50c7c`) are verified and replied to on x86-64 (Wave 5 loop closed): all `4` ARM64 findings closed, key-ID-free PCA skipping `60.99%/71.89%`, `0/2,304` FP16 overflows, exact `N*=35,575`.

`XHToken/Spark-X2.6-4B` (`4.11B`, Apache-2.0) live RTX 3080 eval just completed. Tier 2 `IH-4` (`2.193 GiB`, `2,333 MiB` peak VRAM) reached `PPL 42.17` vs `40.26` BF16 (`+4.75%`), `84.02%` Top-1, `KL 0.0715`, `22.47 dB` SQNR.

Decode ran `9.96 tok/s` (`2.82x` the BF16 streaming `3.53 tok/s`) at `7.86 J/tok` (`26.4%` below BF16 `10.68 J/tok`). Tier 1 `LUT4` (`2.193 GiB`, `20.44 dB` SQNR, `+62.13%` PPL, `6.85` logit RMSE) stays held for outlier investigation. The `Nanbeige/Nanbeige4.3-3B` dual-loop eval is running now.

The live RTX 3080 `CDQI 1M` run ended in the preregistered `baseline_fit` kill: all three baselines sat near chance loss at `3.15M` tokens. `CDQI` still held `99.5%` induction, `100%` recall, and `98.0%/85.2%` overwrite at `16x` OOD (`L=2048`), with `0/0/0` ANE Q15.16 overflows vs `90-304` `down_proj` overflow rows across the baselines.

Key-ID-free 1-D sort `WD-CSD` pruned `77.2%/76.0%` at `L=1024` and `94.0%/95.7%` at `L=4096` with `0` violations, but Python sparse decode ran `1.3-3.8x` slower (`0.26-0.80x`).

Exact-rational analysis of Loyal Puli 1.5's public codec (`5` base-3 trits/byte = `>99%` of `log2 3`, `143/80 = 1.7875` bits/w block-local, `8x2-bit` gain LUT, `512x512` Hadamard + diagonal) verified its Metal FP16 bit-slip: `mask 0xC000C000` -> `{+0.0, -0.0, +2.0, -2.0}`, then `* 0.5`, zero NaN/Inf reachable.

The same analysis found the Metal FP16 LUT constants `{635/1024, 1761/2048, 1147/1024, 379/256}` diverging from FP32 Triton, and that published benchmarks ran unpacked at 16-bit with only `2` packed parity prompts.

## M1 Max Wave 6 targets

- **Target A: Metal ternary bit-slip + parity gate.** Benchmark a clean Metal bit-slip + `5`-trits/byte + FWHT-512 kernel on M1 Max behind a real `>=100`-prompt packed-vs-unpacked parity gate.

- **Target B: fused Metal `WD-CSD v6` speedup.** Turn the verified zero-violation pruning from Python sparse decode into a measured `>1.5x` wall-clock Metal decode speedup on M1 Max, using key-ID-free PCA clustering over `>=32` queries.

- **Target C: Spark `IH-4` vs `LUT4` Metal/ANE check.** Measure Metal `IH-4` decode bandwidth on Spark's `36`-layer head-gated hybrid sliding-window shapes, and test whether Hadamard-512/diagonal or `Peel2` closes the `13x` logit-RMSE gap between Tier 1 `LUT4` and Tier 2 `IH-4`.
