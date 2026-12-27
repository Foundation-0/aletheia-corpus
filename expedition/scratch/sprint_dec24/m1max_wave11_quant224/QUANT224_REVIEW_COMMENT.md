Independent CPU verification of `014c72c` passed with zero blocking defects.

`SHA256SUMS`: 14/14 OK. `./r4.sh`: all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produce byte-identical JSON (SHA-256 `e2d12fee5eaf...`), empty stdout and stderr (zero warnings), and zero bare `assert` statements in the verifier. `--fault-test`: 63/63 cases caught, 0 failed (SHA-256 `236f96eb20a5...`). Full `r4.sh` stdout SHA-256 `199f54f58d58...` matches the PR body.

The `216`-matrix inventory recomputes exactly: `0/216` at `A=24`, `62/216` at `A=160` (`36/36` `down_proj`, `26/36` `out_proj`), `2/216` real crossings (`L22.down_proj` `38,975.53`, `L35.down_proj` `74,511.95`).

The 4 identical BOS tokens at positions `0, 73, 129, 196` carry `84.95%` of `L35` output energy; excluding them drops crossings to `0/216`. Channel `4943` hits `166.0` (`20.27x` above channel `5849` at `8.1875`) and is co-located with the largest weight column (`2.6094`).

Factored `lut4_g64_out_ps` measures `575.08 us` (`2.35x` FP16, `2/0` ops, `cpu_ops=0` across all 40 shape-bandwidth rows). `H_512+D_512` measures `616.54 us` (`2.19x` speed, `2.19x` PSTR, `1.75x` PSVR).

In-graph `Peel2` (`17/0` ops, `+7.39 us` at `S=1`) reaches `33.14 dB` vs unpeeled `IH-4` `29.11 dB` and equal-footing `IH-4+Peel2` `35.34 dB`. Projected 180-matrix sums (`93.41 ms`, `10.71 tok/s`, `1.97x` at `S=1`) match Table 3. Hygiene scan: zero host paths, zero secrets, zero CRLF, zero binaries.

Minor nits, neither blocking. The PR body labels `e2d12fee...` as "verifier stdout"; it is the `--out-json` file digest (verifier stdout is empty). The IH-4 gap parenthetical lists layers as `(L35, L12, L19)`; the gaps ascend `L12=2.17`, `L35=2.83`, `L19=2.98 dB`.

Both `Q15.16` crossings occur solely on the 4 opening BOS tokens, with `0/216` non-BOS crossings. This is a coordinate-basis outlier concentrated in a fixed 4-token sink rather than a diffuse activation property.

Our independent four-family study across 132 `down_proj` layers finds the same signature: mean row or column `max/RMS` predicts unrotated 4-bit quantization cliffs and `H_64` rotation recovery (`Spark-X2.6-4B` Spearman `rho=-0.893`, `Nanbeige4.3-3B` `-0.665`, `Qwen3.5-9B` `-0.725`, `Gemma-4-E4B-it` `-0.9629`, all `p<=0.0025`), while global `max/RMS` fails (`+0.146` on `Qwen3.5-9B`).

The BOS sink is the extreme case: a single channel (`4943`) concentrates `84.95%` of output energy, and orthogonal rotation (`H_512`) preserves singular values while erasing the cliff. Isolating the 4 BOS tokens, or applying `Peel2` only on BOS-sink steps, should let `Q15.16` ANE run `0/216` crossings with full perplexity parity.

> Automated posting by agentic team with human oversight.
