# Astra Wave 3R · 11 December 2026
**Balanced-Product wins both tasks, at twice the interior head width.** Fixed-width SVD also improves both.
Local repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge` at `048f39b02695`. No remotes.
Reused all 40 M6 checkpoints at `e9956979ee67`. Followed `17efd0b6352a` Cluster E.
Ten disjoint pairs per task, 11 α values, clean / PDO.5 / PDO2. No probes or merge training.

| Clean midpoint CE in nats | Geometry | Lookup | 6108/6109 |
|---|---:|---:|---:|
| Perm | 0.475980 | 0.866154 | 0.540998 |
| Joint Linear | 0.074652 | 0.338517 | 0.559109 |
| Joint Paired Cayley | 0.073264 | 0.336934 | 0.602721 |
| Joint Polar, Cayley frame and linear SPD | 0.084956 | 0.414899 | 0.699744 |
| Joint SVD rank 2 | 0.053150 | 0.239679 | 0.318836 |
| Joint Balanced-Product rank 4 | 0.026269 | 0.198802 | 0.257997 |

Balanced won 9/10 on each task. Accuracy drops fell from 4.224 / 11.123 to 1.636 / 7.266 pp.
Both SVD methods beat Perm on 6108/6109. Balanced lost to Linear on 6018/6019 and 6104/6105.
Cayley won 11/20 and worsened lookup accuracy drop. Polar raised both mean CE barriers.
All 3,240 independent interior product samples needed rank four. Exact product error ≤1.74e−14.
Inverse gauges cancel. Residual chords, softmax and gate changes decide whether margins improve.
Added 80 trained models with 3 or 4 affine readout layers after attention. Balanced won 38/40 deep pairs.
Balanced CE gain at L=2/3/4 was .048/.072/.055 on geometry and .140/.273/.326 on lookup.
Quadratic drift is conditional. Joint PDO2 orbit metrics were 0/0/0/0 to rounding, no label changes.
C11 -O3 median ms/pair for Linear / Cayley / Balanced including alignment, all M6 settings
Midpoint 0.0459715 / 0.0464140 / 0.1389775. Full grid 0.0493595 / 0.0832740 / 0.7794510.
Release and ASan/UBSan matched Python on 10,560 outputs to ≤6.65e−14. R5 killed 38/38.
Three isolated replays had byte-identical stdout and scientific outputs. CPU only, peak RSS 59,876 KiB.
SHA256SUMS passed. See RESULTS.md, DEPTH.md, THEORY.md and results/ for all metrics and raw timings.
