# Outbound Links Harvest — evaccorp/spinorflow (SOP-18)

Date: 2026-12-31 (repo HEAD 3cb46d2b99c83a5321d8b992242ffe33dbe2439f)

## Result: ZERO substantive outbound links

The entire repository (README.md, docs/, reports/, tools/, include/, tests/, Makefile,
BUILD.bazel, build_win.ps1) contains **no outbound links** to:
- Hugging Face hubs/models/datasets
- arXiv papers or DOI links
- External repositories, benchmarks, or documentation

Only URLs found (all non-substantive):
- `https://img.shields.io/badge/...` — four shields.io badge images (C++20, Platforms,
  CUDA sm_80..sm_120a, License MITNC-1.0) in README.md
- `http://www.w3.org/2000/svg` — SVG XML namespace in docs/spinorflow_logo.svg

## Cross-repo outbound references (author graph, fetched via gh api)

| Repo | Outbound references |
|---|---|
| spinorflow | none (badges only) |
| spinor_loop_transformer | `spinor_loop_transformer.pdf` (self-hosted, 1,036,514 B) — self-described "conceptual, LLM-generated working paper", DRAFT NOTICE disclaims validity |
| MarsMV4 | `ARCHITECTURE.md` (self-hosted) |
| HexODE | self-hosted `paper/` LaTeX+PDFs, `weights/SHA256SUMS.txt`, `data/` archives |
| boardpack | self-hosted assets only; claims "zero external URLs" in emitted HTML |

## Implication

No SOP-18 link-graph ancestry to follow. The LLGLAB01 v2 / PDEC1 v4 / .ctrl1 / .mgv3
checkpoint formats consumed by spinorflow's importers are documented only in the
sibling `spinor_loop_transformer` draft PDF (not fetchable here as text) and in
HexODE/MarsMV4 self-hosted docs. No external validation anchors exist.
