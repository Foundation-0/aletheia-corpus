- **Strike ML-6 · HOLD · KG-ML6A FALSIFIED.** B (one stage) and M (Monarch), both b=64, beat random on 35/35 outputs and cut L2/L4 W4 MSE ≥20% in 5/5 seeds. Only M at L0 recovered ≥75% of dense savings in all five. Both failed BF16.
- **KG-ML6B FALSIFIED.** B+V and M+V each won 0/5 jointly (need 4). M+V reduced pooled W4 MSE across 394,788,864 weights by 5.13% vs KH and 7.22% vs identity (need 10/20%). Prefix token and t₄ gains were 7.38/3.28% vs KH and 10.02/4.83% vs identity.
- **Exactness.** FP64 relative L2 ≤3.66e−15. Undoing the gauge before each diagonal gave zero added gate error for both L14 and the separate state/exit test (3,072 distinct entries each). BF16 peak B/M was 0.003018/0.003295 on L0–5, 0.002727/0.003061 on L14, 0.003049/0.003181 on Inkling and 0.001747/0.001854 on Gemma and 0.004479/0.005519 in the extra state/exit probe (limit 0.003).
- **SOP-25.** With M, Dory’s isolated BF16 peak rose from 0.001774 for rounded weights alone to 0.003224 with the inverse rounded too. At L4, M lowered W4 MSE by 24.88% vs KH and mean squared group peaks by 24.89%. The MSE cut persisted after column scrambling (25.14%). Input maps account for 71.05% of KH pooled SSE, limiting output-only gains.
- Five-seed means below give **W3 · W4**, each as **MSE ×10⁶ / token relative L2 / Dory t₄ relative L2**. Dory uses 16-token windows without prefix resets and a separate loop-one L14 probe. Inkling uses four tokens, all 2,304 filters and the union of routed top-eight experts. Gemma uses 16 tokens and all three post-norm gains.

| Gauge | Dory L0–5 | Dory L14 | Inkling L0 | Gemma-4 L0 |
|---|---|---|---|---|
| Identity | 33.15848/0.295348/0.058700 · 6.15866/0.117428/0.024112 | 37.61249/0.347323/0.197004 · 6.97651/0.132492/0.074781 | 38.19836/0.322745 · 7.22214/0.133934 | 84.46394/0.126817 · 15.61794/0.055748 |
| KH | 32.47777/0.263664/0.058008 · 6.01698/0.113934/0.023724 | 37.06716/0.290353/0.166448 · 6.86178/0.122099/0.070153 | 37.02951/0.307849 · 6.89917/0.141485 | 81.45490/0.127965 · 15.00981/0.054525 |
| Random B | 32.48181/0.260671/0.058017 · 6.01766/0.113874/0.023630 | 37.06631/0.294568/0.166216 · 6.86177/0.124325/0.071811 | 37.03538/0.317651 · 6.90005/0.141176 | 81.47915/0.131083 · 15.01449/0.054214 |
| B | 31.14033/0.249325/0.056688 · 5.77077/0.107943/0.023098 | 35.96669/0.274042/0.153890 · 6.65925/0.115291/0.066371 | 32.09058/0.293448 · 5.98982/0.133258 | 77.14650/0.122546 · 14.21670/0.050401 |
| M | 30.71673/0.244318/0.056484 · 5.69264/0.105904/0.022968 | 35.66850/0.280542/0.159162 · 6.60423/0.113169/0.065109 | 30.99844/0.283564 · 5.78864/0.132018 | 75.76625/0.121372 · 13.96232/0.050659 |
| B+V | 31.11965/0.249999/0.056728 · 5.76653/0.107794/0.023090 | 35.96669/0.274042/0.153890 · 6.65925/0.115291/0.066371 | — | — |
| M+V | 30.72146/0.244977/0.056515 · 5.69309/0.105744/0.022944 | 35.66850/0.280542/0.159162 · 6.60423/0.113169/0.065109 | — | — |
| Dense | 27.95875/0.224194/0.053653 · 5.18108/0.095769/0.021767 | 34.01737/0.239496/0.132722 · 6.29155/0.099729/0.057035 | — | — |

**Output W4** entries give mean cut vs identity / paired recovery of dense savings (%). Adding online input KH separately to B+V/M+V reduced prefix W4 token L2 by 3.365/2.636% but increased t₄ L2 by 0.11/0.18%. Both ablations were excluded from the gates.

| Fit | L0 out | L1 down | L2 out | L3 down | L4 out | L5 O | L14 out |
|---|---|---|---|---|---|---|---|
| B | 31.710/65.920 | 16.358/34.367 | 26.038/55.417 | 14.372/30.576 | 28.168/48.279 | 17.388/46.306 | 27.958/46.319 |
| M | 36.603/76.090 | 19.587/41.150 | 31.350/66.724 | 17.680/37.612 | 32.963/56.498 | 23.479/62.529 | 32.806/54.351 |
| Dense | 48.105 | 47.600 | 46.985 | 47.007 | 58.344 | 37.550 | 60.360 |

| 52 layers | Design / Haar FLOPs (% of 8,232,405,632) | BF16 bytes (% of W4 Stage 1b, 3,049,876,280 B) | CPU inverse µs / GDP 1461.03 µs | CPU inverse µs / down 8004.04 µs |
|---|---|---|---|---|
| B | 22,523,904 (0.2736%) / 22,843,392 (0.2775%) | 20,447,250 (0.6704%) | 11.594 (0.794%) | 11.905 (0.149%) |
| M | 42,971,136 (0.5220%) / 43,290,624 (0.5259%) | 40,894,482 (1.3409%) | 29.021 (1.986%) | 29.277 (0.366%) |

- Single-core FP32 medians across modes compare warm inverses to matvecs. M exceeded 1.5% on GDP. Haar counts five FLOPs per three-term dot. OpenMP QC-5 took 28.9/435.4 ms per GDP/down stage. **R4 3/3** in 77.630/74.154/75.842 s, peak 2.064 GiB, zero bare assertions or stderr bytes, identical JSON and stdout. All 35 dense fits and seeds 202–505 block fits were prepared offline. Seed 101 blocks were refitted live.
- **SHA-256** PROTOCOL.md `e0dc2705f4620fcf4e3a1016d5505518463d5779efd2187a0a42eb4c5a4e6833` · results_ml6.json `63b2b0dee1e3ab8e1e9ea5e2ffc435c43b3042a52dd3bfe865212442cc7b7c25` · r4.json `c9d162b89a24efb33c27caa5c8383870037dd112ecd9b0845fccba4546531009`
