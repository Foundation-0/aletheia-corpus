# Dory 2.0-4B CrystalSpec v2
**BLOCKED**

The build returned `NO_DOMINANT_ARM`. All 15 v2 trials, including controls, had higher STEM NLL than the prototype. None used fewer weight bytes.  
The W8 variant added 217,055,232 bytes. Maths PPL rose to 2.218926928211772 and STEM NLL to 1.7450348993549003. See [all results](ABLATION_AUDIT.csv).  
The v2 column covers the temporary equal-size model (`V2_EQ_iso`, selected by prose NLL). There is no release winner.

| Four loops on the RTX 3080 | BF16 | Stage-1B Prototype | CrystalSpec v2 diagnostic |
|---|---:|---:|---:|
| Payload bytes | 8232405632 | 3049760000 | 3049760000 |
| Greedy tok/s | 1.518976919499574 | 6.43836950491537 | 7.0406922925432305 |
| WT2 PPL | 10.558710365529638 | 10.345641339825923 | 10.439512534020938 |
| C4 PPL | 19.2908303506168 | 18.999068499427114 | 19.1261270714984 |
| Maths PPL | 2.276606914878089 | 2.2077395514355693 | 2.2165554711552655 |
| WT2-1024 PPL | 8.226944774506997 | 8.283041989752704 | 8.318467958078362 |
| pooled NLL | 2.259131153471207 | 2.255586779914767 | 2.248527825235579 |
| prose NLL | 2.7350711007643596 | 2.765442631633784 | 2.737880685436625 |
| STEM NLL | 1.7806975088494226 | 1.7430595277750662 | 1.7566109904676113 |
| Pooled KL vs BF16 | 0 | 0.08107043456510815 | 0.07215492164199228 |
| Top-1 agreement vs BF16 | 1 | 0.862635311683464 | 0.8656215005599104 |
| GEN_12 | 12/12 | 12/12 | 12/12 |
| 8K passkey (per loop, shared) | 100%, 100% | 100%, 100% | 100%, 100% |
| λ_L fixed / rescaled | -0.05215 / 0.34059 | -0.04930 / 0.33993 | -0.04930 / 0.34367 |
| NVML measured Hz | 99.99926470738103 | 99.9981757281474 | 100.00001994522486 |
| nvml_avg_power_w | 36.61572567631704 | 73.48024547283703 | 79.65839273927392 |
| energy_j_per_tok | 24.105968750000102 | 11.764906249999513 | 11.385578124999483 |
| energy_tok_per_j | 0.041483501881665545 | 0.0849985523684085 | 0.08783041045621436 |
| energy_wh_run | 0.4285505555555574 | 0.20915388888888023 | 0.2024102777777686 |
| Test peak allocation (bytes) | 4449963520 | 3846874112 | 3892506112 |
| EXIT_VRAM_MIB | 2 | 2 | 2 |

Each timing includes one 64-token prompt and 64 greedy tokens using the same runtime and shared BF16 KV. BF16 streamed layers from CPU. NLL covers 2,679 predictions. Test peaks exclude calibration and reference regeneration.
`UNCONTROLLED_LAPTOP_NOT_CLAIMED`. GPU telemetry targeted 100 Hz and excludes CPU power. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).  
The single 8K midpoint key was reused in both modes. Shared KV changed 77/1,024 predictions. Q8 ran and Q4 was rejected. Only fixed conditioning contracted for v2.
Self-speculation ran at 6.694456041270984 tok/s (62/63 accepted). Early exit ran at 10.660383919657265 tok/s. Repeat, tie and speculative mismatches were 0/64 each.  
The temporary checkpoint SHA-256 was 8e8c4d13af90e4cdfdda4cb5d1d228b6cc9141cec6668d449e2f74a9d7f8ce69. It was removed after testing.
R4 CPU 3/3 PASS, zero bare assertions. The [local card](MODEL_CARD_DRAFT.md) passed AProS --dupes with 0 errors and 0 warnings. Card and scaffold scans found 0 internal IDs and 0 user paths. OpenMDW-1.1 matched the prototype.
`verify_v2.py` stopped because the build selected no model. The seal exited 1 before publishing checks. SHA256SUMS and dry_run.log were never generated and have no digests. No upload.
[seal.log](seal.log) SHA-256 is a31bc0c433ee2743c41bd251bf43937f6499cf028c375160b5acc71f4383ccb9. [BUILD_FINDINGS.md.sha256](BUILD_FINDINGS.md.sha256) holds this report’s exact SHA-256 because embedding it would change the file.  
The build and all diagnostic runs ended at 0 allocated bytes. Final nvidia-smi memory use was 2 MiB (< 50 MiB).
