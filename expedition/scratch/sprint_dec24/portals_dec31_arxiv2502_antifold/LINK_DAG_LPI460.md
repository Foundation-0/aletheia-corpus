# LINK_DAG_LPI460 — Depth 0→1→2 Link DAG

**Portals:** `arXiv:2502.17779v1` & `https://antifold.com/`
**Harvest date:** 2024-12-31
**SOPs applied:** SOP-18 (lossless T0 harvest), SOP-9 (non-main branches + open PRs), SOP-10 (author/org public repos)

---

## Depth 0: Portal Roots

### Portal A: arXiv:2502.17779v1
- **URL:** `https://arxiv.org/html/2502.17779v1`
- **Title:** "Simulating Time With Square-Root Space"
- **Author:** Ryan Williams (MIT)
- **Venue:** STOC 2025
- **HTML:** 715,543 bytes → 119,041 chars extracted text
- **External links in paper:** 50+ DOI references, arXiv/LaTeXML infrastructure, 1 external thesis PDF (Swamy 1978, Brown)
- **GitHub/HF/dataset links:** NONE

### Portal B: antifold.com
- **URL:** `https://antifold.com/`
- **Title:** "antifold — Computation is state evolution"
- **Owner:** Anoop (GitHub: `amazedsaint`)
- **Type:** Static GitHub Pages site
- **Home HTML:** 8,947 bytes
- **External links:** Google Fonts only; JSON-LD → `https://amazedsaint.github.io`
- **GitHub/HF/arXiv links in pages:** NONE

---

## Depth 1: antifold.com Sub-pages (all fetched)

| Page | URL | Size (bytes) | Content Type |
|------|-----|-------------|--------------|
| thesis | antifold.com/thesis.html | 7,590 | Philosophical essay |
| research | antifold.com/research.html | 4,101 | 5 research area descriptions |
| experiments | antifold.com/experiments.html | 4,026 | 3 "structured observations" (not proofs) |
| writing | antifold.com/writing.html | 3,382 | Essay index |
| education | antifold.com/education.html | 7,091 | Interactive article index |
| about | antifold.com/about.html | 2,301 | Team description (no names) |
| contact | antifold.com/contact.html | 2,065 | Contact page |
| writing/computation-and-waste | antifold.com/writing/computation-and-waste.html | 6,084 | Landauer principle essay |
| writing/learning-as-evolution | antifold.com/writing/learning-as-evolution.html | 6,206 | Continuous dynamics essay |
| writing/why-stability-matters | antifold.com/writing/why-stability-matters.html | 6,075 | Stability/homeostasis essay |

**Depth 1→2 links from antifold pages:** NONE (no external links to GitHub, HF, arXiv, or any other portal)

---

## Depth 1: GitHub Org/User — `amazedsaint` (SOP-10)

**Profile:** Anoop, "Builder, Dreamer, Doer", blog: antifold.com, location: 0x7C00
**Public repos:** 34 (all `isPrivate==false`)

### SOP-9 Scan Results (non-main branches + open PRs)

| Repo | Language | Stars | Default Branch | Non-Main Branches | Open PRs |
|------|----------|-------|---------------|-------------------|----------|
| Aletheia | Python | 2 | main | none | none |
| atg-special-relativity | Lean | 5 | main | `claude/organize-docs` | none |
| fluxformer | Python | 1 | main | none | none |
| qtx | Python | 1 | main | none | none |
| automata-eml | Python | 4 | main | none | none |
| duckfly | HTML | 4 | main | none | none |
| grqm | Python | 0 | main | none | none |
| spark | Python | 1 | master | none | none |
| runl | Python | 1 | main | `claude/organize-docs` | none |
| ShaderIntel | JavaScript | 1 | main | none | none |
| droidring | TypeScript | 2 | main | none | none |
| amazedsaint.github.io | HTML | 2 | main | none | none |
| codev | TypeScript | 58 | main | none | **PR#1: "Prompt enhancements for project buildout"** |
| agent-swarm-dotnet | — | 0 | main | none | none |
| agent-swarm-langchain | — | 1 | main | none | none |
| clocoloop | Shell | 9 | main | none | none |
| consoleAGI | TypeScript | 0 | main | none | none |
| distributed_nn | — | 0 | main | none | none |
| gpt-terminal-plugin | TypeScript | 33 | main | none | none |
| hardhat-zk | TypeScript | 1 | master | none | none |
| jevduck | TypeScript | 1 | main | none | none |
| lbm | Python | 1 | main | none | none |
| medagi | TypeScript | 0 | main | none | none |
| openai-agent | TypeScript | 37 | main | none | none |
| placechat | — | 0 | main | none | none |
| qubicon | — | 0 | main | none | none |
| simplweb | C | 0 | main | none | none |
| chatgpt-plugin-node-todo | TypeScript | 9 | main | none | none |
| gpt-nodejs-plugin | TypeScript | 0 | main | none | none |
| glassmarchy | Python | 0 | main | none | none |

### Depth 2: Repo Content Summaries (pillar-relevant repos)

#### `amazedsaint/Aletheia` — NAME COLLISION with Foundation-0/aletheia
- **Description:** "Epistemology based compiler POC" / "An epistemic compiler for computational belief certification through adversarial falsification"
- **Contents:** `aletheia/` (Python package), `aletheia_certificate.md`, `solidity/` (on-chain anchoring), `requirements.txt`
- **Key features:** SHA256-based deterministic seed derivation, adversarial test generation, JSON belief certificates with stable hashing, Solidity contracts for on-chain verification, plugin architecture (adversaries/oracles/implementations)
- **Pillar match:** `verification_swarm` — conceptual overlap (adversarial falsification, certificates) but DIFFERENT project from Foundation-0/aletheia

#### `amazedsaint/atg-special-relativity`
- **Description:** "Lean 4 proofs of three-relay geometry, optimal two-slice speed recovery and Lorentz rigidity in flat spacetime"
- **Pillar match:** `pure_math_formal` (Lean 4 formal proofs), `physical_engineering` (special relativity)

#### `amazedsaint/fluxformer`
- **Description:** "Holonomy Based Transformer Architecture"
- **Pillar match:** `architecture_silicon` (holonomy, recurrent state transport)

#### `amazedsaint/qtx`
- **Description:** "Quasicrystal Transformers: Aperiodic Block-Sparse Attention and Aperiodic Positional Encoding from First Principles"
- **Pillar match:** `architecture_silicon` (attention patterns, sparse structures)

#### `amazedsaint/grqm`
- **Description:** "Reflective Holonomy: GR-QM Interface - Validation Code and Reproducibility Package"
- **Pillar match:** `physical_engineering` (general relativity / quantum mechanics interface)

#### `amazedsaint/automata-eml`
- **Description:** (none)
- **Pillar match:** `pure_math_formal` (automata theory)

#### `amazedsaint/duckfly`
- **Description:** "Map fly-circuit signals to robot actions in an interactive Microduck simulator for the web and macOS"
- **Pillar match:** `bio_connectome` (fly circuit), `physical_engineering` (robot control)

#### `amazedsaint/jevduck`
- **Description:** "A research simulator for Jev decisions over Microduck robots in shared MuJoCo physics"
- **Pillar match:** `bio_connectome`, `physical_engineering`

#### `amazedsaint/spark`
- **Description:** "SPaR-K: Structure-Pseudo-Randomness with Kinetic Attention for Enhanced Transformer Reasoning"
- **Pillar match:** `architecture_silicon`

#### `amazedsaint/runl`
- **Description:** "Formally verified Safe Online Router & Canary Firewall for any LLM fleet"
- **Pillar match:** `verification_swarm` (formal verification, canary/fail-closed)

#### `amazedsaint/ShaderIntel`
- **Description:** "WebGPU physics (rigid bodies, joints, MLS-MPM fluids, cloth, smoke), a WGSL shader library, GPU neural networks and rollback netcode, with executable correctness laws"
- **Pillar match:** `physical_engineering` (physics simulation), `architecture_silicon` (GPU)

#### `amazedsaint/droidring`
- **Description:** "Peer-to-peer, end-to-end encrypted group chat for AI coding agents. MCP server + Discord-style web UI + TUI. Hyperswarm P2P transport, Ed25519+XChaCha20 group crypto, per-room shared notes and knowledge graph."
- **Pillar match:** `verification_swarm` (multi-agent coordination)

---

## Depth 2: arXiv Paper Reference Links (DOIs, no code repos)

The arXiv paper contains 50+ DOI references to prior work including:
- Hopcroft-Paul-Valiant 1975 (block-respecting TMs, O(t/log t) space simulation)
- Cook-Mertz STOC 2024 (Tree Evaluation algorithm)
- Hopcroft-Ullman 1968 (one-tape O(√t) space)
- Paul-Pippenger-Szemerédi-Trotter 1983 (NTIME[n] ≠ TIME[n])
- Pippenger 1977 (circuit evaluation)
- Space hierarchy theorem (Stearns-Hartmanis-Lewis 1965)
- Swamy 1978 PhD thesis (Brown University, circuit evaluation exposition)

**No GitHub repositories, no HuggingFace repos, no dataset URLs are linked from the arXiv paper.**

---

## DAG Summary

```
arXiv:2502.17779v1 (Ryan Williams, STOC 2025)
├── 50+ DOI references (prior complexity theory work)
├── 1 external PDF (Swamy 1978 thesis, Brown)
└── NO GitHub/HF/dataset links

antifold.com (Anoop / amazedsaint)
├── 10 sub-pages (thesis, research, experiments, writing×4, education, about, contact)
│   └── ZERO external links from any sub-page
└── GitHub: amazedsaint (34 public repos)
    ├── Aletheia (Python) — epistemic compiler, NAME COLLISION with Foundation-0/aletheia
    ├── atg-special-relativity (Lean) — formal proofs, non-main: claude/organize-docs
    ├── fluxformer (Python) — holonomy transformer
    ├── qtx (Python) — quasicrystal attention
    ├── grqm (Python) — GR-QM interface
    ├── automata-eml (Python) — automata
    ├── duckfly (HTML) — fly-circuit → robot
    ├── jevduck (TypeScript) — MuJoCo robot simulator
    ├── spark (Python) — SPaR-K attention
    ├── runl (Python) — verified LLM router, non-main: claude/organize-docs
    ├── ShaderIntel (JavaScript) — WebGPU physics
    ├── droidring (TypeScript) — P2P agent chat
    ├── codev (TypeScript) — OPEN PR#1
    └── 21 additional repos (agent tools, plugins, themes)
```

**Total nodes in DAG:** 2 portals + 10 antifold sub-pages + 34 GitHub repos + 50+ DOI refs = ~96 nodes
**Total edges (portal→repo):** 1 (antifold.com → amazedsaint GitHub via JSON-LD)
**Total edges (repo→external):** 0 (no repo links to other portals)
