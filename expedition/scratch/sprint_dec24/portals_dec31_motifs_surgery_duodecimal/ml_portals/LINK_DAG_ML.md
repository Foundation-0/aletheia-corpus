# LINK_DAG_ML.md — T0 Portal Link DAG (Depth 0→1→2)

Excavation date: 2026-12-31. All links public, zero CAPTCHA bypass.

---

## Portal A: `https://attention-motifs.github.io/v2/index.html`

**Depth 0:** `index.html` (7,776 bytes) — "Motifs in Attention Patterns of Large Language Models"

### Depth 1 (direct links from index.html):
| Link | Type | Fetched | Size |
|------|------|---------|------|
| `vis/attnpedia/index.html` | HTML tool | Yes | 239,249 B |
| `vis/embeds/patterns/index.html` | HTML tool | Yes | 160,246 B |
| `vis/embeds/heads/index.html` | HTML tool | Yes | 202,875 B |
| `vis/clustering/index.html` | HTML tool | Yes | 163,379 B |
| `vis/cluster_trends/index.html` | HTML tool | Yes | 104,352 B |
| `ablations/index.html` | HTML tool | Yes | 216,258 B |
| `patterns/index.html` | HTML tool | Yes | 74,314 B |
| `patterns/single.html` | HTML tool | No (depth 2) | — |
| `figures/classifications.html` | HTML figure | Yes | 13,067 B |
| `figures/head_embed_table.html` | HTML figure | Yes | 12,871 B |
| `figures/covariance-full.pdf` | PDF figure | No (binary) | — |
| `figures/covariance-reduced.pdf` | PDF figure | No (binary) | — |
| `figures/head-dists-heatmap.pdf` | PDF figure | No (binary) | — |
| `figures/head-embed.pdf` | PDF figure | No (binary) | — |
| `figures/pca.pdf` | PDF figure | No (binary) | — |
| `figures/pca-all.png` | PNG figure | No (binary) | — |
| `style.css` | CSS | No | — |
| `interface-map.html` | HTML (commented out) | No | — |
| `https://attention-motifs.github.io/v1/figures/assets/*.jpg` | Images (v1 CDN) | No | — |

### Depth 2 (GitHub repo discovered via search):
| Link | Type | Notes |
|------|------|-------|
| `https://github.com/mivanit/attention-motifs` | Git repo | Jupyter Notebook, 5 stars, created 2025-12-06, pushed 2026-11-16 |
| `→ README.md` | Markdown | Fetched (2,307 B) |
| `→ attention_motifs/` | Python package | Core processing/feature/embedding code |
| `→ notebooks/01..04, A0..A2` | Jupyter | Pipeline notebooks (eq. 5 head distances in nb 03) |
| `→ pipeline_cfg.toml` | TOML config | Pipeline configuration |

---

## Portal B: `https://miv.name/clm-website/`

**Depth 0:** `index.html` (1,482,285 bytes) — "Cyborg Language Models" by Michael Ivanitskiy, Nathan Hu, Lee Sharkey (Dec 2026)

### Depth 1 (external links from index.html):
| Link | Type | Notes |
|------|------|-------|
| `blogpost.pdf` | PDF | Paper PDF (same domain) |
| `https://miv.name/clm` | Paper landing | Cited in repo README |
| `https://github.com/mivanit/cyborg-language-models` | Git repo | GPL-3.0, Python, 6 stars, created 2026-12-13 |
| `https://github.com/mivanit/arke` | Git repo | Agent message bus / swarm monitoring (Python, 0 stars) |
| `https://huggingface.co/datasets/mivanitskiy/clm-data-v1` | HF dataset | Published programs + checkpoints |
| `https://huggingface.co/google/gemma-3-270m` | HF model | Base model (gated) |
| `https://huggingface.co/google/gemma-scope-2-270m-pt` | HF SAE | Gemma Scope 2 SAEs (CC BY 4.0) |
| `https://github.com/bytecodealliance/wasmtime` | Git repo | WASM runtime for program sandbox |
| `https://github.com/RustPython/RustPython` | Git repo | Python interpreter in WASM |
| `https://github.com/mivanit/wasm-safe-eval` | Git repo | Safe eval wrapper (referenced in README) |
| `https://github.com/EleutherAI/lm-evaluation-harness` | Git repo | Benchmark harness |
| `https://transformer-circuits.pub/2021/framework/index.html` | Article | Circuits framework |
| `https://transformer-circuits.pub/2023/monosemantic-features` | Article | Monosemantic features |
| `https://transformer-circuits.pub/2024/scaling-monosemanticity/` | Article | Scaling monosemanticity |
| `https://transformer-circuits.pub/2025/attribution-graphs/methods.html` | Article | Attribution graphs |
| `https://www.neuronpedia.org` | Tool | Neuron explainer |
| `https://openaipublic.blob.core.windows.net/neuron-explainer/paper/index.html` | Paper | Neuron explainer paper |
| `https://arxiv.org/abs/*` (×37) | Papers | Cited references (1412.6550 … 2611.08465) |
| `https://doi.org/*` (×5) | DOIs | Cited references |
| `https://aclanthology.org/2025.findings-acl.881/` | Paper | ACL Findings 2025 |
| `https://papers.neurips.cc/paper_files/paper/2025/file/5b6ce252...-Paper-Conference.pdf` | PDF | NeurIPS 2025 paper |
| `https://storage.googleapis.com/deepmind-media/.../Gemma_Scope_2_Technical_Paper.pdf` | PDF | Gemma Scope 2 tech paper |
| `https://www.goodfire.com/research/neurons-as-an-interpretable-basis` | Article | GoodFire research |
| `https://already-clean.goodfire.com/` | Tool | GoodFire tool |
| `https://www.lesswrong.com/posts/beREnXhBnzxbJtr8k` | Post | LessWrong |
| `https://www.anthropic.com/transparency` | Page | Anthropic |
| `https://developers.googleblog.com/en/introducing-gemma-3-270m/` | Blog | Gemma 3 270M intro |
| `https://www.matsprogram.org/` | Program | MATS |
| `https://ams.mines.edu/` | Institution | Colorado School of Mines AMS |
| `https://x.com/MishaIvanitskiy/status/2133995771066495158` | Social | Author X post |
| `explore/feature.html?cap=131072&latent=*` (×48) | Tool pages | Individual latent browsers |
| `explore/feature-table.html` | Tool page | Feature table |
| `explore/inventory.html?mode=programs` | Tool page | Program inventory |
| `explore/programs.html` | Tool page | Programs browser |
| `explore/rollouts.html` | Tool page | Rollouts browser |

### Depth 2 (GitHub repos fetched):
| Link | Type | Notes |
|------|------|-------|
| `mivanit/cyborg-language-models → README.md` | Markdown | Fetched (5,421 B) — 9-command pipeline, GPL-3.0, wasmtime sandbox |
| `→ cyborg_lm/core/README.md` | Markdown | Core methodology (not fetched, depth 3) |
| `→ cyborg_lm/clm/README.md` | Markdown | Reproduction manual (not fetched, depth 3) |
| `→ example.toml` | TOML | Config template |
| `→ verify.sh` | Shell | Reproduction script |
| `mivanit/arke` | Git repo | Agent message bus (swarm coordination for CLM) |

---

## Portal C: `https://github.com/brianbell-x/surgery`

**Depth 0:** Repo metadata via `gh api` — "Agent context for interpretability and Weight-Space Programming", MIT, Python, 8 stars, 1 fork, created 2026-12-31, pushed 2026-12-31, 0 open issues

### Branches (SOP-9): **1 total** — `main` only (no non-main branches)
### Pull Requests (SOP-9): **0 total** — 0 open, 0 closed, 0 merged

### Depth 1 (repo file tree, 31 blobs):
| Path | Type | Fetched | Size |
|------|------|---------|------|
| `README.md` | Markdown | Yes | 10,474 B |
| `LICENSE` | Legal | No | MIT |
| `pyproject.toml` | Config | No | — |
| `AGENTS.md.example` | Template | No | — |
| `.gitattributes` / `.gitignore` | Config | No | — |
| `.agent-notes/glossary.md` | Markdown | Yes | 5,638 B |
| `.agents/skills/using-wsp/SKILL.md` | Skill | Yes | 3,340 B |
| `.agents/skills/using-decision-models-for-interpretation/SKILL.md` | Skill | Yes | 2,086 B |
| `src/microscope/__init__.py` | Python | No | — |
| `src/microscope/reader.py` | Python | Yes | 9,419 B |
| `src/microscope/manifold.py` | Python | Yes | 7,103 B |
| `src/microscope/probes.py` | Python | Yes | 19,103 B |
| `src/microscope/temporal_search.py` | Python | Yes | 5,535 B |
| `src/microscope/verify.py` | Python | Yes | 16,801 B |
| `src/microscope/linalg/__init__.py` | Python | No | — |
| `src/microscope/linalg/ridge.py` | Python | Yes | 5,048 B |
| `src/microscope/linalg/orthogonal.py` | Python | Yes | 3,699 B |
| `src/microscope/linalg/manifold_math.py` | Python | Yes | 10,468 B |
| `src/microscope/hooks/__init__.py` | Python | No | — |
| `src/microscope/hooks/clef.py` | Python | Yes | 7,460 B |
| `src/microscope/hooks/residuals.py` | Python | Yes | 5,861 B |
| `src/tests/` (×8 files) | Tests | No | — |

### Depth 2 (SOP-10: brianbell-x public repos scan — 10 total, all `isPrivate=false`):
| Repo | Description | Lang | Stars | Pushed |
|------|-------------|------|-------|--------|
| `brianbell-x/codehygiene` | Code readability/hygiene model | Python | 317 | 2026-12-03 |
| `brianbell-x/ssd-ransomware-guard` | 89KB ternary decision model in SSD SRAM for ransomware rollback | C | 63 | 2026-11-16 |
| `brianbell-x/surgery` | Interpretability + Weight-Space Programming | Python | 8 | 2026-12-31 |
| `brianbell-x/microwsp` | Tiny file format, dual Python/JS runtime, neural linker for compiled small NNs | Python | 0 | 2026-12-03 |
| `brianbell-x/weight-compression` | Lossless LLM weight compression research | HTML | 0 | 2026-07-23 |
| `brianbell-x/disk-lens` | Windows folder storage analyzer (NT kernel parallel scanning) | Rust | 0 | 2026-11-21 |
| `brianbell-x/draftkings-api` | DraftKings public-read helpers | Python | 0 | 2026-11-05 |
| `brianbell-x/espn-api` | ESPN NFL data collection | Python | 0 | 2026-11-05 |
| `brianbell-x/fanduel-api` | FanDuel API contracts | Python | 0 | 2026-11-05 |
| `brianbell-x/unifi-tools` | UniFi network mgmt for AI agents (73 tools + MCP server) | Python | 0 | 2026-09-11 |

**Adjacent tools/portals discovered (SOP-10):** `microwsp` (neural linker for compiled small NNs — directly adjacent to WSP), `weight-compression` (lossless LLM weight compression — adjacent to BF16 disk merges), `ssd-ransomware-guard` (ternary decision model in SRAM — adjacent to clef-flash decision models), `codehygiene` (code readability model — adjacent to program legibility in CLM).

---

## Author-Graph Cross-Links (Depth 2 discovery):

```
mivanit (Michael Ivanitskiy)
├── attention-motifs (repo) ──→ attention-motifs.github.io/v2 (portal A)
├── cyborg-language-models (repo) ──→ miv.name/clm-website (portal B)
├── arke (repo) ──→ used by CLM swarm for agent coordination
└── wasm-safe-eval (repo) ──→ used by CLM for sandboxed program execution

brianbell-x
├── surgery (repo) ──→ portal C
│   ├── references: Qwen/Qwen3.5-9B + Cloudflare/clef-flash
│   └── adjacent: microwsp, weight-compression, ssd-ransomware-guard, codehygiene
└── (no direct link to mivanit found)

Cross-portal convergence:
  mivanit/attention-motifs ──[same author]── mivanit/cyborg-language-models
  Both concern: decomposition of LLM computation into interpretable units
  (attention head clusters ↔ SAE latent programs)
```
