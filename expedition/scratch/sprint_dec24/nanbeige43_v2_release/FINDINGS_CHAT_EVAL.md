# Nanbeige4.3-3B · RTX 3080 Laptop GPU · official chat template
Four held-out messages, 289 next tokens including system and role markers, cached chunks ≤8. Cross-entropy and KL in nats.

| Model | Cross-entropy | PPL | Top-1 agreement % | KL from BF16 | Logit RMSE |
|---|---:|---:|---:|---:|---:|
| BF16 streaming | 4.918831344191794 | 136.84259780649268 | 100 | 0 | 0 |
| Tier 2 IH-4 | 4.784835783527888 | 119.68170776221422 | 79.23875432525952 | 0.27767931864009165 | 1.1962299990363943 |

Greedy, default thinking, 96 new tokens maximum. Only final answers count.
| Model | P1 arithmetic | P2 algebra | P3 Python | P4 logic | P5 prose |
|---|---|---|---|---|---|
| BF16 streaming | PASS | FAIL | FAIL | FAIL | FAIL |
| Tier 2 IH-4 | PASS | FAIL | FAIL | FAIL | FAIL |

NVML board energy covers the five generations including prefill. BF16 streams six layers.
| Model | Tokens | W | J/tok | tok/J | Wh | Peak board MiB | Peak allocated MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| BF16 streaming | 425 | 38.33233404127897 | 17.806835864785842 | 0.05615820843149142 | 2.102195900703884 | 7233.25 | 6679.4814453125 |
| Tier 2 IH-4 | 416 | 79.768611236344 | 13.160716939828095 | 0.07598370245117222 | 1.5207939574912466 | 3291.1875 | 2747.1923828125 |

NaN = 0, Inf = 0 in checked logits. POST_EXIT_VRAM_MIB=2. WEIGHTS=0 added or changed in expedition. IH-4 SHA-256 unchanged.
Both PPLs fell from the raw run (176.45 and 162.51). Different texts prevent attributing the drop to the template alone.
Both returned exactly 42. P2 cut off during the derivation and P3–P5 ended inside thinking. Neither arm showed a triple repeat.
**HOLD** for Tier 2 IH-4. Four of five answers were incomplete in both arms. This budget cannot establish answer quality or isolate a quantization defect.
[Chat receipt and NVML traces](metrics/nanbeige43_v2_chat_eval_receipt.json)
