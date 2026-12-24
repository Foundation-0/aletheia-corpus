# W18-HF-BLUEPRINT-V2 exact arithmetic (Fraction, no floats)

Mistral-5-Nano hybrid pattern: 32 M-layers + 28 E-layers = 60 (config has 72)

## 1. KV cache at 4K / 32K (F16 KV unless noted)

| model | KV B/token/layer | KV @4K | KV @32K | KV @32K Q8_0 | KV @32K Q4_0 |
|---|---:|---:|---:|---:|---:|
| gemma4_E2B_it | 1024 | 38.5 MiB | 206.5 MiB | 103.2 MiB | 51.6 MiB |
| gemma4_E4B_it | 2048 | 91.0 MiB | 483.0 MiB | 241.5 MiB | 120.8 MiB |
| gemma4_26B_A4B | 8192 | 384.0 MiB | 1728.0 MiB | 864.0 MiB | 432.0 MiB |
| gemma4_31B | 16384 | 1536.0 MiB | 6912.0 MiB | 3456.0 MiB | 1728.0 MiB |
| glimmer_1p5_30B | n/a | n/a | n/a | n/a | n/a |
| inkling2_mini | 4096 | 144.0 MiB | 592.0 MiB | 296.0 MiB | 148.0 MiB |
| mistral5nano_95B_A7B | 512 (+idx 512) | 112.0 + 112.0 idx MiB | 896.0 + 896.0 idx MiB | 448.0 + 448.0 idx MiB | 224.0 + 224.0 idx MiB |
| mistral5nano_95B_A7B (upper: 40 E) | 512 (+idx) | - | - | 640.0 + 640.0 idx MiB | - |
| qwen4_35B_A3B | 2048 | 80.0 MiB | 640.0 MiB | 320.0 MiB | 160.0 MiB |
| devstral_small2_24B | 4096 | 640.0 MiB | 5120.0 MiB | 2560.0 MiB | 1280.0 MiB |

## 2. Max uniform weight bpw that fits each budget (exact)

| model | buget | 4K ctx | 32K ctx |
|---|---|---:|---:|
| gemma4_E2B_it | 3080_8GB(7.2GiB target) | 11.42 | 9.97 |
| gemma4_E2B_it | 3080_10GB(90%) | 14.44 | 12.99 |
| gemma4_E2B_it | 3080_12GB(90%) | 17.45 | 16.00 |
| gemma4_E2B_it | M1Max_32GB(24GiB safe) | 39.59 | 38.14 |
| gemma4_E2B_it | M1Max_64GB(48GiB safe) | 79.83 | 78.38 |
| gemma4_E4B_it | 3080_8GB(7.2GiB target) | 7.26 | 6.09 |
| gemma4_E4B_it | 3080_10GB(90%) | 9.19 | 8.03 |
| gemma4_E4B_it | 3080_12GB(90%) | 11.13 | 9.96 |
| gemma4_E4B_it | M1Max_32GB(24GiB safe) | 25.31 | 24.14 |
| gemma4_E4B_it | M1Max_64GB(48GiB safe) | 51.09 | 49.92 |
| gemma4_26B_A4B | 3080_8GB(7.2GiB target) | 2.15 | 1.48 |
| gemma4_26B_A4B | 3080_10GB(90%) | 2.75 | 2.08 |
| gemma4_26B_A4B | 3080_12GB(90%) | 3.35 | 2.68 |
| gemma4_26B_A4B | M1Max_32GB(24GiB safe) | 7.74 | 7.07 |
| gemma4_26B_A4B | M1Max_64GB(48GiB safe) | 15.73 | 15.06 |
| gemma4_31B | 3080_8GB(7.2GiB target) | 1.46 | n/a |
| gemma4_31B | 3080_10GB(90%) | 1.96 | 0.32 |
| gemma4_31B | 3080_12GB(90%) | 2.45 | 0.82 |
| gemma4_31B | M1Max_32GB(24GiB safe) | 6.08 | 4.44 |
| gemma4_31B | M1Max_64GB(48GiB safe) | 12.67 | 11.04 |
| glimmer_1p5_30B | 3080_8GB(7.2GiB target) | 1.97 | 1.77 |
| glimmer_1p5_30B | 3080_10GB(90%) | 2.49 | 2.29 |
| glimmer_1p5_30B | 3080_12GB(90%) | 3.01 | 2.81 |
| glimmer_1p5_30B | M1Max_32GB(24GiB safe) | 6.82 | 6.62 |
| glimmer_1p5_30B | M1Max_64GB(48GiB safe) | 13.74 | 13.54 |
| inkling2_mini | 3080_8GB(7.2GiB target) | 2.18 | 1.81 |
| inkling2_mini | 3080_10GB(90%) | 2.76 | 2.39 |
| inkling2_mini | 3080_12GB(90%) | 3.35 | 2.98 |
| inkling2_mini | M1Max_32GB(24GiB safe) | 7.65 | 7.28 |
| inkling2_mini | M1Max_64GB(48GiB safe) | 15.46 | 15.09 |
| mistral5nano_95B_A7B | 3080_8GB(7.2GiB target) | 0.59 | 0.39 |
| mistral5nano_95B_A7B | 3080_10GB(90%) | 0.76 | 0.55 |
| mistral5nano_95B_A7B | 3080_12GB(90%) | 0.92 | 0.72 |
| mistral5nano_95B_A7B | M1Max_32GB(24GiB safe) | 2.11 | 1.91 |
| mistral5nano_95B_A7B | M1Max_64GB(48GiB safe) | 4.27 | 4.07 |
| qwen4_35B_A3B | 3080_8GB(7.2GiB target) | 1.01 | 0.82 |
| qwen4_35B_A3B | 3080_10GB(90%) | 1.28 | 1.09 |
| qwen4_35B_A3B | 3080_12GB(90%) | 1.55 | 1.37 |
| qwen4_35B_A3B | M1Max_32GB(24GiB safe) | 3.55 | 3.36 |
| qwen4_35B_A3B | M1Max_64GB(48GiB safe) | 7.18 | 6.99 |
| devstral_small2_24B | 3080_8GB(7.2GiB target) | 2.22 | 0.41 |
| devstral_small2_24B | 3080_10GB(90%) | 2.87 | 1.05 |
| devstral_small2_24B | 3080_12GB(90%) | 3.51 | 1.69 |
| devstral_small2_24B | M1Max_32GB(24GiB safe) | 8.23 | 6.42 |
| devstral_small2_24B | M1Max_64GB(48GiB safe) | 16.82 | 15.00 |

## 3. Candidate build weight sizes (exact GiB)

| gemma4_E2B_it @ 6.5 bpw | 3.88 GiB |
| gemma4_E2B_it @ 8.0 bpw | 4.77 GiB |
| gemma4_E4B_it @ 4.5 bpw | 4.19 GiB |
| gemma4_E4B_it @ 5.0 bpw | 4.65 GiB |
| gemma4_E4B_it @ 6.0 bpw | 5.59 GiB |
| gemma4_26B_A4B @ 2.0 bpw | 6.01 GiB |
| gemma4_26B_A4B @ 4.0 bpw | 12.02 GiB |
| gemma4_26B_A4B @ 6.0 bpw | 18.03 GiB |
| gemma4_31B @ 2.0 bpw | 7.28 GiB |
| gemma4_31B @ 4.0 bpw | 14.56 GiB |
| gemma4_31B @ 6.0 bpw | 21.84 GiB |
| gemma4_31B @ 8.0 bpw | 29.13 GiB |
| glimmer_1p5_30B @ 2.0 bpw | 6.93 GiB |
| glimmer_1p5_30B @ 4.0 bpw | 13.87 GiB |
| glimmer_1p5_30B @ 6.0 bpw | 20.80 GiB |
| glimmer_1p5_30B @ 8.0 bpw | 27.73 GiB |
| inkling2_mini @ 2.0 bpw | 6.14 GiB |
| inkling2_mini @ 3.0 bpw | 9.22 GiB |
| inkling2_mini @ 4.0 bpw | 12.29 GiB |
| inkling2_mini @ 6.0 bpw | 18.43 GiB |
| inkling2_mini @ 8.0 bpw | 24.58 GiB |
| mistral5nano_95B_A7B @ 2.0 bpw | 22.17 GiB |
| mistral5nano_95B_A7B @ 3.0 bpw | 33.25 GiB |
| mistral5nano_95B_A7B @ 4.0 bpw | 44.33 GiB |
| mistral5nano_95B_A7B @ 4.25 bpw | 47.10 GiB |
| mistral5nano_95B_A7B @ 4.5 bpw | 49.87 GiB |
| qwen4_35B_A3B @ 2.0 bpw | 13.23 GiB |
| qwen4_35B_A3B @ 3.0 bpw | 19.85 GiB |
| qwen4_35B_A3B @ 4.0 bpw | 26.46 GiB |
| qwen4_35B_A3B @ 6.0 bpw | 39.69 GiB |
| devstral_small2_24B @ 4.0 bpw | 11.18 GiB |
| devstral_small2_24B @ 4.5 bpw | 12.58 GiB |
| devstral_small2_24B @ 6.0 bpw | 16.77 GiB |
| devstral_small2_24B @ 8.0 bpw | 22.36 GiB |

## 4. Effective bpw of live existing GGUF baselines (measured bytes / live params)

| Inkling-2-Mini UD-IQ1_S | 7.23 GiB | 2.35 bpw |
| Inkling-2-Mini UD-IQ2_XXS | 7.90 GiB | 2.57 bpw |
| Inkling-2-Mini UD-Q2_K_XL | 8.51 GiB | 2.77 bpw |
| Inkling-2-Mini UD-Q4_K_M | 15.47 GiB | 5.04 bpw |
| Inkling-2-Mini Q8_0 (ggml) | 25.91 GiB | 8.43 bpw |
| Qwen4 UD-IQ1_S | 19.81 GiB | 2.99 bpw |
| Qwen4 UD-Q2_K_XL | 25.78 GiB | 3.90 bpw |
| Qwen4 UD-Q4_K_M | 32.77 GiB | 4.95 bpw |
| Qwen4 Q2_K (ggml) | 25.94 GiB | 3.92 bpw |
| Qwen4 Q4_K_M (ggml) | 30.63 GiB | 4.63 bpw |
| Devstral Q3_K_L | 11.55 GiB | 4.13 bpw |
| Devstral Q4_K_M | 13.35 GiB | 4.78 bpw |
| Mistral5Nano ggml-org Q2_K | 41.19 GiB | 3.72 bpw |
| Mistral5Nano ggml-org MXFP4 | 49.72 GiB | 4.49 bpw |
| Mistral5Nano botdevhq MLX-64GB | 41.50 GiB | 3.74 bpw |
| Mistral5Nano botdevhq MLX-48GB | 32.78 GiB | 2.96 bpw |
| Mistral5Nano LookAtMyQuant-24GB | 23.91 GiB | 2.16 bpw |

## 5. Mistral 5 Nano: fits on M1 Max (exact peak at 32K ctx, fp8 KV)
| 2.00 bpw | 22.17 GiB w | peak 24.09 GiB | budget 24 GiB | NO |
| 3.00 bpw | 33.25 GiB w | peak 35.17 GiB | budget 24 GiB | NO |
| 4.00 bpw | 44.33 GiB w | peak 46.26 GiB | budget 24 GiB | NO |
| 4.25 bpw | 47.10 GiB w | peak 49.03 GiB | budget 24 GiB | NO |
| 4.50 bpw | 49.87 GiB w | peak 51.80 GiB | budget 24 GiB | NO |
| 2.00 bpw | 22.17 GiB w | peak 24.09 GiB | budget 48 GiB | FIT |
| 3.00 bpw | 33.25 GiB w | peak 35.17 GiB | budget 48 GiB | FIT |
| 4.00 bpw | 44.33 GiB w | peak 46.26 GiB | budget 48 GiB | FIT |
| 4.25 bpw | 47.10 GiB w | peak 49.03 GiB | budget 48 GiB | NO |
| 4.50 bpw | 49.87 GiB w | peak 51.80 GiB | budget 48 GiB | NO |

## 6. RTX 3080 8 GB: pure-GPU verdicts at 4K (exact peak)
| gemma4_E2B_it @ 6.5 bpw | peak 4.26 GiB | FIT <=7.2 |
| gemma4_E2B_it @ 8.0 bpw | peak 5.16 GiB | FIT <=7.2 |
| gemma4_E4B_it @ 5.0 bpw | peak 5.09 GiB | FIT <=7.2 |
| gemma4_E4B_it @ 6.0 bpw | peak 6.02 GiB | FIT <=7.2 |
| gemma4_26B_A4B @ 2.0 bpw | peak 6.73 GiB | FIT <=7.2 |
| gemma4_31B @ 2.0 bpw | peak 9.13 GiB | NO |
| glimmer_1p5_30B @ 2.0 bpw | peak 7.28 GiB | NO |
| inkling2_mini @ 2.0 bpw | peak 6.63 GiB | FIT <=7.2 |
| qwen4_35B_A3B @ 2.0 bpw | peak 13.72 GiB | NO |
| devstral_small2_24B @ 2.0 bpw | peak 6.57 GiB | FIT <=7.2 |

## 7. Qwen4 MoE hybrid -ot: expert share of the 56.82B checkpoint (config arithmetic)
| routed expert params | 32212254720 (56.7% of live 56.82B) |
| active experts/token 8/256 | 3.12% of routed bytes read/token |
| experts @ 3.0 bpw | 11.25 GiB CPU | active/token 360 MiB |
| experts @ 4.0 bpw | 15.00 GiB CPU | active/token 480 MiB |

## 8. Mistral 5 Nano base facts
| base id | mistralai/NemoChonk-Nano-95B-A7B-Preview (mistralai/Mistral-5-Nano-95B-A7B redirects here) |
| total params (README) | 95.2B | active | 6.7B |
| stored precision | MXFP4 experts, 58.98 GiB repo bytes |
| experts | 512, top-10 + 1 shared, expert_hidden 4096, latent 768 |
| attention | 72 layers, 16 q heads / 1 kv head, hd 256, DSA topk 2048, fp8 KV |
