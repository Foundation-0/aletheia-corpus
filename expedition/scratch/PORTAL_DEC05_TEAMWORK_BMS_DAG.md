# Portal Dec-05 Nested-Link DAG & License Audit — Teamwork + BMS (`SOP-18` / `SOP-9`)

- **Date (UTC):** `2026-12-05`
- **Scope:** Live public HTTP fetch of `5` root portals (Depth 0) + cycle-safe triage of high-signal outbound links (Depth 1 -> Depth 2, public-only, zero CAPTCHA/paywall bypass).
- **Quarantine Policy (`SOP-9`):** Repositories with `license: NONE` (no OSI SPDX license) are strictly **QUARANTINED** (zero code copied or derived; read-only metadata/scholarly citation only).

---

## 1. Depth 0 — Root Portals (`5/5` HTTP `200 OK`)

| ID | Root URL | HTTP | Bytes | Title | Primary Cluster |
|---|---|---:|---:|---|---|
| **P1** | `https://arxiv.org/html/2610.17184v1` | `200` | `483,535` | *DuoDiscover: Scaling Autonomous Discovery Beyond the Evaluation Bottleneck* (Agarwal et al., UC Berkeley / Stanford / Google, 2026-10-12) | DuoDiscover (`2610.17184v1`) |
| **P2** | `https://research.google/blog/advancing-science-engineering-with-antigravitys-teamwork-feature/` | `200` | `204,756` | *Advancing science & engineering with Antigravity’s `/teamwork`* (V. Mirrokni, Google Research, 2026-11-13) | Teamwork / Research Harnesses |
| **P3** | `https://antigravity.google/blog/autonomous-codebase-optimization-with-teamwork/` | `200` | `238,175` | *Autonomous Codebase Optimization with Antigravity & Gemini* (Antigravity & Google Research Team, 2026-12-03) | Teamwork / Codebase Opt |
| **P4** | `https://arxiv.org/html/2403.04571v2` | `200` | `150,002` | *Machine Learning and Information Theory Concepts towards an AI Mathematician* (Y. Bengio & E. S. Whitammer, 2026-10-08) | AI Mathematician (`2403.04571v2`) |
| **P5** | `https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z/518402#518402` | `200` | `128,956` | *Is the order type of the Bashicu Matrix System the proof-theoretic ordinal of $Z_2$?* (hzy / A. P. Goucher / H. Jeon / E. Jeřábek, 2026-11-28..12-05) | BMS / $Z_2$ Ordinal |

---

## 2. Cycle-Safe Outbound Link DAG (Depth 0 -> Depth 1 -> Depth 2)

```text
[D0: P1 arXiv:2610.17184v1 (DuoDiscover)]
  ├─[D1] https://github.com/FlashML-org/FreeToken/pull/619  (MERGED 2026-10-07, +75/-14, 2 files: spin-wait CPU MoE pool)
  │       └─[D2] https://github.com/FlashML-org/FreeToken   (Apache-2.0, 17,903*, non-main branches: df11-online-quant, feat/cpu-moe-fp8-block, ...)
  ├─[D1] https://github.com/vllm-project/tpu-inference      (Apache-2.0, 485*, moving to vllm-jax, active PRs & TPU branches)
  ├─[D1] https://github.com/algorithmicsuperintelligence/openevolve (Apache-2.0, 7,944*, 10+ open PRs)
  ├─[D1] https://github.com/NVlabs/kda                      (NOASSERTION; non-main branch: copilot/add-mit-license, 260927-kda-for-kda)
  ├─[D1] https://github.com/facebook/zstd                   (meta/zstd, NOASSERTION / dual BSD-3+GPL-2, default=dev)
  ├─[D1] https://sites.google.com/view/dpc4-2026/home       (DPC4 CPU Data-Prefetcher Competition)
  └─[D1] https://mlsys26.flashinfer.ai                      (SOL-Exec / FlashInfer-Bench)

[D0: P2 research.google/blog/.../teamwork-feature/]
  ├─[D1] https://antigravity.google/blog/teamwork-when-ai-becomes-a-research-partner (HTTP 200; Long Proof pattern, Deep Review, RISC-V, Eigen/ParlayHash)
  ├─[D1] https://arxiv.org/abs/2609.15983                   (Stellar Colosseum: Many-Agent Harness for Long-Horizon Math/TCS)
  ├─[D1] https://arxiv.org/pdf/2606.03303                   (LEAP: Agentic Formal Math in Lean 4; Weil conjectures 1.8M LoC / 28,800 subagents)
  ├─[D1] https://arxiv.org/abs/2610.17184                   (-> P1, cycle closed)
  ├─[D1] https://github.com/sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound (Apache-2.0, Lean 4 Tarjan Deque ordinal bound)
  ├─[D1] https://github.com/lockqueue/intmul                (Apache-2.0, O(n log n) 2D grid intmul + Lean 4 + C/GMP bit-exact)
  ├─[D1] https://github.com/goranzuzic/high-dimensional-steiner-spanners (Apache-2.0, Lean 4 formal proof)
  ├─[D1] https://github.com/samsonzhou/ada-stream           (license: NONE — QUARANTINED)
  ├─[D1] https://arxiv.org/abs/2609.24931                   (Courtade-Kumar conjecture, 50M LoC Lean 4)
  ├─[D1] https://arxiv.org/abs/2611.06717 / 2611.12867 / 2611.03604 / 2611.09809 / 2610.08735 / 2610.27502 (TCS/Math results)
  └─[D1] https://research.google/blog/analyzing-technical-documents-with-deep-review/ (Deep Review STOC 2027 survey N=70)

[D0: P3 antigravity.google/blog/autonomous-codebase-optimization-with-teamwork/]
  ├─[D1] https://arxiv.org/abs/2610.17184                   (-> P1, cycle closed)
  ├─[D1] https://arxiv.org/abs/2506.13131                   (AlphaEvolve)
  ├─[D1] https://arxiv.org/abs/2608.09874                   (ArchAgent v2: cascaded evolutionary DPC4 prefetcher, +3.82%, >40d)
  ├─[D1] https://github.com/vllm-project/tpu-inference      (-> D1 under P1, cycle closed)
  └─[D1] https://webs.um.es/aros/papers/pdfs/ssingh-dpc26.pdf (BertiGO human-best DPC4 prefetcher, +3.52%)

[D0: P4 arXiv:2403.04571v2 (AI Mathematician)]
  └─[D1] https://imo-grand-challenge.github.io/             (IMO Grand Challenge; rest are internal citation anchors to classical ML/RL/Coq/Lean refs)

[D0: P5 MathOverflow 518288/518402 (BMS vs |Z_2|)]
  ├─[D1] https://arxiv.org/abs/2307.04606                   (R. Hunter, Well-Orderedness of the Bashicu Matrix System, HTTP 200)
  ├─[D1] https://github.com/apgoucher/z2_eq_bm4             (license: NONE — QUARANTINED; 46,027 LoC / 217 Lean v4.33.0-rc1 files; 0 sorry; 0 custom axioms; exposition/exposition.tex)
  │       └─[D2] https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean (Apache-2.0, 8*, branches: main, zfc-constructible [-7/+0], claude/determined-noether-96yy62 [-1/+0])
  └─[D1] https://mathoverflow.net/questions/480149/consequences-of-recent-claims-of-ordinal-analysis-of-z-2 (Linked MO thread)
```

---

## 3. Linked Public GitHub Repository Audit Matrix (`SOP-9`)

All repositories verified live via `gh api` (`isPrivate == false` on all `11/11` audited repos).

| Repo | Source Portal | `isPrivate` | SPDX License | Policy | Default Branch | Non-Default Branches (`SOP-9`) | Open PRs (sampled `<=10`) | Pushed (UTC) | High-Signal Findings |
|---|---|---:|---|---|---|---|---:|---|---|
| `apgoucher/z2_eq_bm4` | P5 (`D1`) | `false` | **`NONE`** (upstream subdir `Z2BM4/Source/Foundation/LICENSE` is `Apache-2.0`) | **QUARANTINED** (no code copy) | `master` | None (`[master]`) | `0` | `2026-12-04T11:09Z` | `46,027` LoC / `217` Lean `v4.33.0-rc1` files; `0` `sorry`, `0` custom `axiom` decls; includes `exposition/exposition.tex` (`c48c241`) |
| `EgoFakeFantasy/BMS-Well-Ordering-Lean` | P5 -> `z2_eq_bm4` (`D2`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | `zfc-constructible` (`0` ahead, `7` behind), `claude/determined-noether-96yy62` (`0` ahead, `1` behind) | `0` | `2026-10-28T07:28Z` | Upstream Apache-2.0 BMS Stage 0–4 Lean 4 well-ordering proof & fixed-height $Z_2$ derivation |
| `sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound` | P2 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-11-13T22:05Z` | Lean 4 formal proof beating every finitely iterated $\alpha_k$ for Tarjan's Deque Conjecture (`Solution/Ackermann.lean`, `DirectProof.lean`) |
| `lockqueue/intmul` | P2 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-11-10T07:54Z` | $O(n\log n)$ 2D grid integer multiplication + Lean 4 formalizations + C/GMP bit-exact up to $10^9$ bits (`MANIFEST.sha256`) |
| `goranzuzic/high-dimensional-steiner-spanners` | P2 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-11-14T10:39Z` | Lean 4 verified lower bound on constant-stretch high-dimensional Steiner spanners |
| `samsonzhou/ada-stream` | P2 (`D1`) | `false` | **`NONE`** | **QUARANTINED** | `main` | None (`[main]`) | `0` | `2026-11-06T16:49Z` | Adaptive data analysis streaming PDF/proof; unlicensed — quarantined |
| `FlashML-org/FreeToken` | P1 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | `30+` active (`df11-online-quant`, `feat/cpu-moe-fp8-block`, `feat/cpu-moe-layer-formats`, `bench-serve`, ...) | `10+` | `2026-12-05T07:47Z` | PR `#619` merged `2026-10-07`: `perf(moe): spin-wait the cpu moe pool between layers` (`+75/-14`, `2` files) |
| `vllm-project/tpu-inference` | P1/P2/P3 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | `30+` active (`PD_engine`, `aahila/tpu-rhs-quant`, `atwigg/fix-onehot-moe-uninit-nan`, `add_deepseek_case`, ...) | `10+` | `2026-12-05T08:26Z` | Moving to `vllm-project/vllm-jax`; hosts 4 of 5 DeepSeek-V4 Pallas reference kernels |
| `algorithmicsuperintelligence/openevolve` | P1 (`D1`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | `claude/issue-150-20250716-1049`, `revert-466-...` | `10+` | `2026-12-05T02:10Z` | OSS AlphaEvolve baseline used in DuoDiscover Table 1 |
| `NVlabs/kda` | P1 (`D1`) | `false` | **`NOASSERTION`** | **CHECK LICENSE FILE BEFORE REUSE** | `main` | `260927-kda-for-kda`, `codex/hf-kernels-docs`, `copilot/add-mit-license`, `pages`, `wishlist` | `6` | `2026-12-03T06:25Z` | Kernel Design Agents (CUDA); note open branch `copilot/add-mit-license` |
| `facebook/zstd` (`meta/zstd`) | P1 (`D1`) | `false` | **`NOASSERTION`** (dual BSD-3/GPL-2) | **DUAL-LICENSED** | `dev` | `30+` active (`bmi2-mode-unification`, `cctx-static-bmi2`, `cli_traces_div0`, ...) | `10+` | `2026-12-05T02:34Z` | Target of DuoDiscover `1.16x` byte-identical instruction-count speedup |
