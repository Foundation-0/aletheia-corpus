---
library_name: werrio
license: other
license_name: bsl-1.1
license_link: https://github.com/pCwOrM/werr/blob/main/LICENSE
tags:
- fractal-neural-synthesis
- zero-vram
- tinyml
- edge-ai
- formal-verification
- lean4
- arm-cortex-m4
- system-1
---

# FNS Core 24B — Constant-Storage Procedural Weight Derivation

[![arXiv: 2611.32393](https://img.shields.io/badge/arXiv-2611.32393%20%5Bcs.LG%5D-b31b1b.svg?logo=arxiv&logoColor=white)](https://arxiv.org/abs/2611.32393)
[![alphaXiv: 2611.32393](https://img.shields.io/badge/alphaXiv-2611.32393%20(Poster%20v2)-6d28d9.svg)](https://www.alphaxiv.org/abs/2611.32393)
[![SSRN: 7659198 (v4.0)](https://img.shields.io/badge/SSRN-7659198%20(v4.0)-005a9c.svg?logo=elsevier&logoColor=white)](https://papers.ssrn.com/abstract=7659198)
[![Zenodo v4.0](https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.22774934%20(v4.0)-024dad.svg?logo=zenodo&logoColor=white)](https://doi.org/10.5281/zenodo.22774934)

**Fractal Neural Synthesis (FNS)** replaces static $O(N)$ tensor weight matrices with deterministic on-the-fly weight synthesis from a **24-byte complex quadratic coordinate seed** `Θ = (cₓ, cᵧ, zoom)` under `f_c(z) = z² + c`.

## Verified Engineering Metrics (`Paper 1 v4.0`)

- **Persistent Storage:** `24 Bytes` (`3 × float64`, `O(1)` constant)
- **Bare-Metal ARM Cortex-M4 (Q16.16 Fixed-Point):** `1,326 Bytes` total Flash (`.text = 1,302 B`, `.rodata = 24 B`, `.bss = 0 B`)
- **Formal Verification (Lean 4):** Machine-checked `ZMod 9` principal sub-ideal closure (`I₃ = {0, 3, 6}`) and Q16.16 overflow safety (`0 sorry`)
- **Epistemic Boundary:** Designed for deterministic System-1 reflex boundaries and embedded edge controllers (explicitly bounded by Shannon/Kolmogorov capacity; complementary to System-2 LLMs)

## Quick Start

```bash
pip install werrio
```

- **Foundational Monograph (v4.0):** [`arXiv:2611.32393 [cs.LG]`](https://arxiv.org/abs/2611.32393) · [Zenodo Concept DOI `10.5281/zenodo.22774934`](https://doi.org/10.5281/zenodo.22774934) · [SSRN `7659198`](https://papers.ssrn.com/abstract=7659198)
- **Formal Verification Paper:** [`arXiv:2609.33066`](https://arxiv.org/abs/2609.33066)
- **Live Browser Playground:** [`werr-lab/fractal-neural-synthesis-playground`](https://huggingface.co/spaces/werr-lab/fractal-neural-synthesis-playground)
- **Project Page:** [https://werr.io](https://werr.io)
- **Code Repository:** [https://github.com/pCwOrM/fractal-neural-synthesis](https://github.com/pCwOrM/fractal-neural-synthesis)