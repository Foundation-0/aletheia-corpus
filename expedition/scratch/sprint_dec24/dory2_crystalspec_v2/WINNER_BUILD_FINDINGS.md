STILL_MIXED

Neither arm strictly beat both references. Arm A lost on WT2, C4, geometric mean, pooled NLL and STEM NLL against Stage-1B. Arm B lost on C4 (+0.142532 PPL), STEM NLL (+0.012771) and greedy speed (−0.775281 tok/s) against Stage-1B. Both had higher prose NLL than BF16.

| RTX 3080 Laptop, four loops | BASE_BF16 | ANCESTOR_STAGE1B | V2_EQ_RMS_GAUGE (A) | V2_PARETO_W8_GAUGE (B) |
|---|---:|---:|---:|---:|
| Payload bytes | 8,232,405,632 | 3,049,760,000 | 3,049,760,000 | 3,266,815,232 |
| WT2 PPL ↓ | 10.558710365529638 | 10.345641339825923 | 10.40913265009317 | 10.29816318160386 |
| C4 PPL ↓ | 19.2908303506168 | 18.999068499427114 | 19.2096558295384 | 19.141600547374978 |
| Math PPL ↓ | 2.276606914878089 | 2.2077395514355693 | 2.184812764159551 | 2.184107199622369 |
| WT2-1024 PPL ↓ | 8.226944774506997 | 8.283041989752704 | 8.220825251970622 | 8.189144167419629 |
| k4_geomean ↓ | 7.740160205356412 | 7.570871151158474 | 7.587804226673134 | 7.550991642138134 |
| Pooled NLL ↓ | 2.259131153471207 | 2.255586779914767 | 2.261950733340985 | 2.2512978386415736 |
| Prose NLL ↓ | 2.7350711007643596 | 2.765442631633784 | 2.7572935656471027 | 2.744183159916863 |
| STEM NLL ↓ | 1.7806975088494226 | 1.7430595277750662 | 1.764012541883563 | 1.75583003439553 |
| Pooled KL vs BF16 ↓ | 0.0 | 0.08107043456510815 | 0.06663971308571512 | 0.055780030401624124 |
| Top-1 agreement vs BF16 ↑ | 1.0 | 0.862635311683464 | 0.8783128032848078 | 0.8850317282568122 |
| GEN_12 ↑ | 12/12 | 12/12 | 12/12 | 12/12 |
| 8K key, per-loop / shared ↑ | hit / hit | hit / hit | hit / hit | hit / hit |
| Greedy tok/s ↑ | 1.518976919499574 | 6.43836950491537 | 6.992294185457974 | 5.663088142717051 |
| Peak PyTorch allocation during candidate probes (bytes) | n/a | n/a | 3844251648 | 4063928320 |

Wins/ties/losses vs Stage-1B were 6/2/5 for A and 8/2/3 for B. Against BF16 they were 7/2/4 and 8/2/3. BF16 is its own reference for KL and Top-1. Both references already scored 12/12 and retrieved the same key in both cache modes.

The geometric mean uses WT2, C4 and Math. NLL, KL and Top-1 cover 2,679 predictions. Timing includes a 64-token prompt and 64 greedy tokens. BF16 streamed from CPU. Both reference rows are archived. Only the BF16 logits needed for comparison were regenerated.

Both arms used 405 adapted tensors, fold 0.25, ReLU² 0.15, ridge 0.60, unclipped W8 and a 90% W4 down-projection floor. The 5,120 calibration tokens share no 128-token windows with the scored blocks. The original Stage-1A maths calibration text repeats internally.

RMS normalisation ranked L8, L6 and L3 highest. A demoted L10, L43 and L51 for a 0 B delta. B kept 16 down projections, all 29 attention outputs and L39.v_proj in W8 and added 217,055,232 B (207 MiB), for 3.042 GiB vs 2.840 GiB.

NVML sampled A at 99.99370 Hz and B at 99.99470 Hz. UNCONTROLLED_LAPTOP_NOT_CLAIMED. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

R4 CPU 3/3 PASS, zero bare asserts. Final allocation 0 B. EXIT_VRAM_MIB=2 (< 50). This run wrote zero weights in expedition. Unrelated checkpoints already exist elsewhere in the tree.

No staged path. Full winner verification and the release card were skipped. DRY_RUN_COMPLETE=NOT_RUN. SHA256SUMS absent. Apros 0/0 on these findings only. No upload.

The guarded run took 10 min 36 s. See [results](V2_SURGICAL_RESULTS.json), [GPU log](surgical.log) and [CPU checks](surgical_r4.log).
