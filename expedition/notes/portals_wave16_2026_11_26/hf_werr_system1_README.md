---
license: other
license_name: bsl-1.1
license_link: https://github.com/pCwOrM/werr/blob/main/LICENSE
library_name: werrio
pipeline_tag: zero-shot-classification
datasets:
- pCwOrM/werr_open_decisions
language:
- en
- tr
tags:
- system-1
- edge-triage
- zero-vram
- zero-shot-classification
- deterministic-ai
- agentic-benchmarks
---

# WERR System-1 Triage — Universal Fractal Natural Language Decision Map

Deterministic, sub-5ms System-1 cognitive triage and routing engine (`noul` binary, `choice` categorical, `score` ordinal) powered by **Fractal Neural Synthesis** and evaluated across `1,205` open decision trajectories in [`pCwOrM/werr_open_decisions`](https://huggingface.co/datasets/pCwOrM/werr_open_decisions).

## Verified Benchmark Results

| Benchmark | Result | Latency / Footprint |
| :--- | :--- | :--- |
| **WindTunnel WebMCP** | **100% (49/49)** | `3.35 ms`, `0 VRAM` |
| **Sierra Tau-Bench** | **100% Tool Schema Adherence** | `0.38 ms` |
| **JevBench (`N=231`)** | **93.1% Pass (`100%` TypeSafe)** | `0.0%` Prompt-Injection Bypass |
| **Jevenator 2** | **38.0× speedup** | CPU-only deterministic execution |

## References

- **Paper (`arXiv:2609.25498`):** [Universal Fractal Natural Language Decision Map: Real-Time Edge Triage Across Heterogeneous Domains](https://arxiv.org/abs/2609.25498)
- **Dataset:** [`pCwOrM/werr_open_decisions`](https://huggingface.co/datasets/pCwOrM/werr_open_decisions)
- **Repository:** [`github.com/pCwOrM/werr`](https://github.com/pCwOrM/werr)
