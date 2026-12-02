# WAVE-37 / Portal 347 Receipt — Amazon Ergo (2026-12-01, CPU-only, 0 weight downloads, Law-4 N0)
| Repo (commit) | Params tot/act | Arch | Ctx | Vocab | License | Disk GB |
|---|---|---|---|---|---|---|
| Ergo (5700ec7d) | 1.1055T/55B | MoE 64L, SWA512+global/4, 256 ReLU² top-8 | 1M | 262144 | Ergo OWL ($20M MaaS) | 626.1 |
| Ergo-bf16 (f47e685e) | 1.1055T/55B | same, BF16 master | 1M | 262144 | same | 2215.8 |
| Ergo-mxfp8 (badd2eca) | 1.1055T/55B | same, E4M3 dyn [1,32] | 1M | 262144 | same | 1167.3 |
| Ergo-dspark (dd6ea892) | 3.24B/dense | 5L EAGLE draft, fusion[1,16,31,46,61], block-8, Markov r256 | 1M | 262144 | same | 6.48 |
Top-5 verified mechanisms: (1) hybrid SWA-512 + global-every-4 (48/16) + GQA 64/8 + QK-norm; (2) 256 non-gated ReLU² experts, top-8 sigmoid + √8 scale + router_bias aux-free balancing; (3) shared expert 2× width kept BF16 + per-expert output RMSNorm; (4) sandwich norms + learnable post-attention/post-FFN residual scales (index-verified); (5) MXFP4 E8M0/32 native 626 GB + DSpark confidence/rank-256-Markov block-8 acceptance (Turbo 2,200 tok/s).
Top-3 transfers: A=MXFP4↔BlockH4-G64 parity arm + ReLU² quant-friendly FFN + expert-output-norm containment (SiliQuant/S253); B=micro sigmoid-MoE router (pure-ℚ/Lean) + ReLU² CPU activation + DSpark Markov/confidence drafter for aletheia-prover-0.5b (S254); C=SGLang#54467 / vLLM#71117 open-PR review + dspark auto_map missing-module issue (SOP-23).
Fit verdict: NO Ergo model fits 8 GiB VRAM + 31 GiB RAM (626 GB ≫ envelope; 27.5 GB/token active ⇒ ~13 tok/s CPU ceiling; DSpark needs the 1.1T target) — strictly architecture-study. SOP-19 gate 3/7 (opt4/arch2/math1-lexical); SOP-16 heritage N0.
SHA-256 REPORT: 7d47d7cc0b4d02ffdc88fcd77410f6e5eee250a31e88018759535949900434db
SHA-256 DAG: 891139a94324060f6a64804cb4863251d588d3b96534f3dc3b45ff9b7bd26c75
SHA-256 INTERPOSE: 925bc24d34653a431aff75ca1dd023a60d2448eb07fda5eb0ba9be32d3776357
SHA-256 frontier_portals.md (post-append): 55500ccc7f6d30d55c6aa7b9dab891100e02eddb19c2c38b503f74b0dcf75c87
SHA-256 AUDIT_LOG.md (post-append): d9662edcb300c2f6b29ca430019281fd5eaa09bf7d48d8dabbb33a02fba78009
