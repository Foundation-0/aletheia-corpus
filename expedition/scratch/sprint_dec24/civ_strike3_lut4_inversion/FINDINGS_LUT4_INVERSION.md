# SphereMap v3 on RTX 3080 Laptop · 8 GiB · offline
**Keep IH‑4 as the fidelity default. Offer signed S63 LS3 as a speed option.** No arm dominates distortion, PPL and speed across models. A near-zero PPL change on four passages does not establish distributional fidelity.
For BF16 probabilities $p_t$, quantized $q_t$, target $y_t$ and logit change $d_t$, subtract the two log-softmax losses and add/subtract the teacher mean.
$$\log(\mathrm{PPL}_q/\mathrm{PPL}_p)=\overline{D_{KL}(p_t\Vert q_t)}+\overline{(p_t-e_{y_t})^\top d_t}.$$
[Metal study, CPU scoring](https://github.com/Moissanite-Labs/quant/blob/aa6eafe44464373876d1f6dbbebc0ea7db17f41f/studies/m1max-spark-x26-4b-metal-ih4-lut4/data/spark_36l_ablation_244tok.csv) gives IH 0.071275−0.022913 and LUT 0.110583−0.108970 nats. Target alignment canceled 98.5% of LUT KL. PPL losses 1.9954/0.0650 give 30.7× (33× from two-decimal PPLs). Lower SQNR means larger normalized weight error.
RTX fused LUT ΔNLL by passage was −.119, −.052, +.107, +.100. WikiText‑2 reverses the ranking. This identifies sample cancellation, without inferring a unique weight-level cause.
## Paired dense BF16 forwards on 180 Spark and 343 active Gemma projections
Read codes left to right. H/D = H64 alone/after seeded signs. I/L = TFP6 beam-8 IH‑4/S63 LUT4. R/L/3 = RMS/fixed-code least squares/three fits with reassignment.
Cells give mean SQNR dB / relative ‖EX‖% / signed gain % / PPL / KL nats / Top‑1 % / WT2 PPL. E is weight error, X identical BF16 inputs. Primary targets are 244 Spark passage or 255 Gemma chat tokens.
|Rotation, codec, scale|Spark-X2.6-4B|Gemma-4-E4B-it|
|---|---|---|
|HIR|22.352 / 5.18 / -0.704 / 42.17 / 0.0715 / 84.0 / 10.99|22.369 / 13.42 / -0.640 / 99.15 / 0.3468 / 74.9 / 56.38|
|HIL|22.452 / 5.11 / -0.564 / 42.02 / 0.0697 / 84.8 / 11.03|22.468 / 13.44 / -0.516 / 99.79 / 0.3405 / 75.7 / 57.16|
|HLR|20.390 / 6.50 / -0.975 / 42.57 / 0.1158 / 71.3 / 10.79|20.422 / 16.87 / -0.891 / 68.84 / 0.4445 / 74.9 / 58.02|
|HLL|20.551 / 6.37 / -0.878 / 43.26 / 0.1113 / 74.6 / 10.68|20.580 / 16.89 / -0.889 / 72.11 / 0.4479 / 72.9 / 59.90|
|DIR|22.351 / 5.18 / -0.722 / 42.31 / 0.0718 / 82.4 / 11.88|22.369 / 13.36 / -0.644 / 85.72 / 0.3223 / 73.7 / 54.43|
|DIL|22.452 / 5.11 / -0.577 / 42.08 / 0.0684 / 83.2 / 11.68|22.468 / 13.37 / -0.541 / 86.74 / 0.3191 / 74.5 / 53.55|
|DLR|20.390 / 6.50 / -0.941 / 40.09 / 0.1309 / 75.0 / 11.32|20.422 / 16.98 / -0.891 / 100.21 / 0.5831 / 71.4 / 62.60|
|DLL|20.551 / 6.37 / -0.873 / 39.48 / 0.1261 / 75.8 / 11.46|20.581 / 16.97 / -0.825 / 100.77 / 0.5703 / 70.6 / 65.07|
|HL3|20.909 / 6.11 / -0.853 / 42.87 / 0.1044 / 77.5 / 10.56|20.931 / 16.23 / -0.773 / 70.53 / 0.4482 / 71.8 / 54.14|
|DL3|20.909 / 6.11 / -0.828 / 40.30 / 0.1109 / 78.7 / 11.23|20.932 / 16.24 / -0.763 / 80.40 / 0.4351 / 70.2 / 62.73|
Signed LS3 local gain products are .737/.722 versus measured final residual norm ratios .985/.991. [All layers](layers.csv) include absolute ‖EX‖ and drift. Stacked local ‖EX‖ rose from 408 to 481 on Spark and 7,923 to 9,590 on Gemma (HIR→DL3).
Fixed-code LS uses ⟨w,c⟩/‖c‖². Norm matching uses ‖w‖/‖c‖. Unit-gain IH brought Spark bias to +.004% yet PPL rose to 42.41. Matching both moments needs an offset in general.
Spark H/D LS3 outer-level clipping accounted for 8.35% of weight SSE in both, with 1.56% of error energy in the native block DC direction. Using absmax before assigning codes gave D PPL 41.05. Neither statistic accounts for the sign effect.
[All controls](factorial.csv) include absmax, uniform 16-level, gain, norm and affine fits. [Methods](METHOD.md) detail rounding, the extra affine storage and sampling limits.
## Live packed decode versus streamed BF16
128 cached greedy steps after first output, full head. Board peak during decode, 100 Hz NVML, **UNCONTROLLED_LAPTOP_NOT_CLAIMED**. PPL shows primary / chat / WT2 (512 targets, model BOS where defined). KL and agreement use primary (Qwen chat 261). Y denotes a pass.
|Model and codec|tok/s|MiB|W|J/tok|PPL|KL|Top‑1 %|P1–5|
|---|---:|---:|---:|---:|---|---:|---:|---|
|Spark BF16|2.91|6447|36.05|12.397|40.26 / 35.88 / 10.67|0.0000|100.0|YNYYY|
|Spark IH‑4|11.96|2899|79.68|6.664|42.17 / 36.83 / 10.99|0.0715|84.0|YNYYY|
|Spark DL3|24.87|2919|77.53|3.117|40.37 / 36.53 / 11.23|0.1096|79.5|YNYYY|
|Gemma BF16|2.94|6481|37.59|12.805|79.65 / 79.65 / 43.46|0.0000|100.0|YYYYY|
|Gemma IH‑4|30.68|3273|74.41|2.425|98.16 / 98.16 / 56.13|0.3421|74.9|YYYYY|
|Gemma DL3|38.33|3295|78.76|2.054|80.18 / 80.18 / 63.35|0.4361|70.6|YYYYY|
|Qwen BF16|0.67|6721|32.52|48.339|10.51 / 10.51 / 7.54|0.0000|100.0|YYYYY|
|Qwen IH‑4|19.69|6165|79.84|4.054|10.19 / 10.19 / 7.79|0.0664|87.0|YNYYY|
|Qwen DL3|24.08|6175|79.60|3.306|10.37 / 10.37 / 8.35|0.1099|82.4|YYNYY|
Qwen fixed P2 (9→7) but failed P3, excluding n from the sieve. Spark P2 was 11/1/11. Gemma used graphs for both packed arms. Spark v2 reconstructs dense weights. Fused FP32 dots change rounding.
STREAM
PARITY
CLEAN
