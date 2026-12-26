# ML-5 · Full-layer Quartic-Cayley (QC)
**KG-ML5A — PARTIAL.** Dory’s KH + QC-5 + V beat both Hadamards by ≥5% on MSE and block L2 in 5/5 seeds at W3 and W4. Against identity it cut MSE 43.96%/44.52%, but W3 Gaussian/t₄ L2 fell 15.16%/14.86% (both needed ≥15%). W4 cleared both at 16.44%/15.79%. Gemma failed the identity and storage requirements.

**KG-ML5B — PARTIAL.** Adding V to Dory’s KH + QC-5 improved attention over matched R and KH + head H on both laws in 4/5 seeds per bit. At the required ≥3% it scored 0/5 at each bit (needed ≥4/5). No offline Gemma arm cleared both controls. Cross-model joint wins were 0/5.

Five seeds (101, 202, 303, 404, 505), 16 held-out tokens per law, BF16 then symmetric RTN-64 with FP16 scales. Cells give **pooled MSE · relative block L2 Gaussian/t₄**, averaged across seeds. Gate reductions use paired ratios. JSON includes steps 1, 3 and 5. Dory scores the concatenated residual outputs of separate L1 MLP and L5 attention probes under one residual rotation R.

| Gauge | Gemma L0 W3 | Gemma L0 W4 | Dory L1+5 W3 | Dory L1+5 W4 |
|---|---:|---:|---:|---:|
| Identity | 0.02503 · 0.72550/0.72140 | 0.0052224 · 0.45671/0.45735 | 1.4755e-05 · 0.02784/0.02672 | 2.7242e-06 · 0.01112/0.01064 |
| Block-64 FWHT | 0.017848 · 0.81329/0.83230 † | 0.0032749 · 0.57175/0.58108 † | 1.3983e-05 · 0.02605/0.02502 | 2.5677e-06 · 0.01030/0.00990 |
| Kronecker-Hadamard (KH) | 0.018434 · 0.83069/0.84112 † | 0.003384 · 0.59379/0.59406 † | 1.4041e-05 · 0.02607/0.02504 | 2.5767e-06 · 0.01029/0.00988 |
| Pure QC-5 | 0.022049 · 0.78632/0.80299 † | 0.0043326 · 0.54080/0.54210 † | 1.4454e-05 · 0.02782/0.02660 | 2.667e-06 · 0.01110/0.01058 |
| KH + QC-5 | 0.016817 · 0.81843/0.81964 † | 0.0030866 · 0.57143/0.58224 † | 8.4024e-06 · 0.02363/0.02276 | 1.536e-06 · 0.00929/0.00897 |
| KH + QC-5 + V | 0.016774 · 0.80320/0.81108 † | 0.0030788 · 0.56862/0.57563 † | 8.2681e-06 · 0.02361/0.02274 | 1.5114e-06 · 0.00929/0.00896 |
| Restricted QC-5 | 0.024961 · 0.72078/0.71828 | 0.005198 · 0.45563/0.46101 | — | — |
| Restricted QC-5 + V | 0.024939 · 0.71136/0.72272 | 0.0051911 · 0.44406/0.45237 | — | — |

† These Gemma results require online correction for three learned post-RMS gains and cannot count as zero-cost wins. Only 45/1536 coordinates share gain triples. Naive QC-1 reached 12.60% block error before storage. Restricted QC-5 + V cut MSE only 0.365%/0.599% against the 25% target.
- **Attention.** One V rotation per KV head cancels across all O replicas (Gemma 8, Dory 3). Only a separate split-half pair control rotated Q/K within heads, commuting with Gemma RoPE. Dory W3 attention L2 was 0.29667/0.30042 vs R-only 0.33018/0.32918 and KH + head H 0.30313/0.30754.
- **Invariance.** Worst FP64 Gram defect among gate fits was 1.43e−13 (limit 1e−12). FP64 QC-1 + V replays gave ≤2.50e−15 relative error. After BF16 storage, unquantized peak block L2 for Gemma restricted QC-5 + V was 0.003623 (fails 0.001, as does identity at 0.003261) and Dory KH + QC-5 + V was 0.0001653 (passes). Respective attention peaks were 0.002939 and 0.002083.
- **SOP-25.** Dory’s pure QC-5 lowered the quartic objective 34.53% yet cut W3 MSE only 2.04%. W3 QC-1 gains were 0.068% vs 0.065% on column-scrambled weights. The 32-row advantage did not generalize. The strong gain required a KH start.
- **Storage and online costs.** BF16 increased Dory hybrid + V MSE by 0.012%/0.052% vs direct RTN. An online intermediate H64 reduced mean down-projection L2 by at most 1.51% across model/bit/law cells and earned no offline votes.
- **CPU conversion.** Isolated Gemma L0 restricted QC-5 + V 0.8325 s, Dory KH + QC-5 L1 11.9328 s and L5 with V 6.6730 s (seed 101). Shared Dory fit with V averaged 14.8202 s. Includes folding and rotation, excludes I/O, Gram checks and RTN.
- **Moissanite-Labs/quant.** Hold default integration and Stage-2 GPU PPL. First verify one shared R through Dory’s recurrent path. If exact, prioritize a Dory W4 full-model comparison against KH + head H, with and without V.

Reproduce on this CPU with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_r4.py`.
R4 passed in 157.012, 156.151, 156.284 s with peak RSS 2.611 GiB. JSON and stdout were byte-identical with empty stderr.
- `results_ml5.json` SHA-256 `52042d40c075a8f90eca72ece3f42efd45210c2f98bc082991f63100f500f594`
- stdout SHA-256 `48660e5f3a216b109638b18cb38a69fa181081d216924c3254511aab55f6616b`
