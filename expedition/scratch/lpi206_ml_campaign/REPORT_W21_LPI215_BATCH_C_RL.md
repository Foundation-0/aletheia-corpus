# LPI-215 Batch C: preliminary findings, 2026-12-21
Status: PARTIAL. Full source, branches, contributor graphs, link health and ToS audits are not complete.
Sources are repository README and GitHub API, accessed 2026-12-21; claims below are not runtime verification.
## env-rl
- https://github.com/gke-labs/env-rl, HEAD 65f6bc1231973f376b63860357ebcb179a34f6c1, Apache-2.0.
- gVisor actors run ate-env-guest; ate-env-api uses Substrate lifecycle, router and mTLS; guest executes commands and transfers files.
- Suspend/resume checkpoints free workers; durable object-store and local async modes differ; digest-pinned images derive templates with cached golden snapshots.
- Python fleet SDK schedules warm pools and lookahead; gRPC, HTTP/MCP and port proxy expose operations; SWE-bench loader supplies eval and step modes.
- This is infrastructure for external trainers/evaluators, not evidence that the platform itself implements a generic reward function. Candidate integration: run code/math test oracles inside isolated actors; validate isolation, determinism, costs and reward integrity first.
- SOP-9 API returned 37 branches including main and 17 open PRs; security-relevant #229 proposes refusing plaintext/no-auth absent opt-in; #221 proposes per-principal port capabilities. Current security posture requires source review.
## awesome-free-fable
- https://github.com/RitOnchain/awesome-free-fable, HEAD 1f0b649010a9f616a9ece67c5fba64969e491ddc, MIT scripts and configs, CC BY 4.0 guide/images, per README.
- This is a single-model local setup guide, not a free provider/grant directory; its sibling awesome-free-ai-apis is a separate repository.
- It lists a community Qwen4-35B-A3B Fable trace distill GGUF and separate PLE engram, llama.cpp, Hugging Face, Unsloth, Cline, Roo Code and OpenCode; local endpoint 127.0.0.1:8091/v1.
- README claims 400 trajectories, no published benchmark, model Apache-2.0, 13.7 to 39.6 GB weights and 11.5 to 21.8 GB engram. Treat model/data license, provenance, ToS, artifact integrity and real memory needs as unverified.
- No claim of official grants, free cloud capacity or model quality is established; do not add credit values to COMPUTE_CREDITS.md without independent provider evidence.
- SOP-9 API: main only, zero open PRs. Commit history, all outbound links and owner graph remain pending; no CAPTCHA or auth bypass attempted.
## magnitude
- https://github.com/magnitudedev/magnitude, HEAD 653e41e1cad013acdb2c8e2bbb8d7c3c15e0ca58, Apache-2.0.
- Current default branch describes a local inference engine, not the requested browser grounding agent. README describes GPU/RAM/SSD MoE expert streaming, prefetch, model-specific kernels, speculative decoding and shared prefix/KV caches; performance claims remain unverified.
- Candidate synergy: benchmark local MoE placement and cache behavior against existing inference systems, with identical models and workloads; no browser-control primitive is established by this initial read.
- SOP-9 API: 64 branches including main, 36 open PRs; #701 multi-GPU expert reuse, #741 decode verification consistency, #712 optional network TLS, #340 SSD prefix cache. Branch contents remain unaudited.
## SOP-19 and ledger
- Raw interposition JSON saved under `scratch/lpi206_ml_campaign/lpi215_batch_c_receipts/`. env-rl: 2/7 keyword hits: rollout and verifier; both lexical only, no exact operator transfer established. Fable and magnitude: 0/7 for the submitted summaries; absence of hits is not proof of irrelevance.
- PI_IDEAS_LEDGER.md appended ALIVE focus and uncertainty; frontier_portals.md appended eight URLs with pending/partial status. Existing LPI-215 already referred to NanoGPT, so the identifier collision needs reconciliation.
- Remaining: full source and branch inspection, SOP-10 public-repo census, endpoint and upstream terms verification, independent evaluation of integrations and security, and complete SOP-18/19 Law-5 review.
