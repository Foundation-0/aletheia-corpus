# Portal Excavation Nested-Link & Author-Graph DAG — PRX / Parity / ArXiv Batch (2026-12-05)

**SOP Compliance:** `SOP-9` (non-`main` branches & open PRs), `SOP-10` (public author-repo graph, `isPrivate == false`), `SOP-18` (depth-1 $\to$ depth-2 cycle-safe public link DAG), `0` CAPTCHA/Cloudflare bypasses, `0` unlicensed code copied into `expedition/`.

---

## 1. Root Portals (Depth 0 — 4 Public URLs)

| ID | Root URL | Canonical Artifact & License | Live Access Status | Fetched SHA-256 |
|---|---|---|---|---|
| `P451` | `https://arxiv.org/pdf/0808.2669` | Aaronson & Watrous (2008), *Closed Timelike Curves Make Quantum and Classical Computing Equivalent*, `arXiv:0808.2669v1` (`Proc. R. Soc. A`, `10.1098/rspa.2008.0350`) | `HTTP 200` (15 pp., 215,117 B, clean) | `eb7674b2b1ff05150090a11640aa3918638aea59a72f7bb914e2b89cb128b164` |
| `P452` | `https://arxiv.org/html/2609.25659v1` | Haviv, De Brouwer, Anand, Ying, Bentaieb, Scalia, Corrada Bravo (2026), *When Riemann flows with Wasserstein: Generative Modeling of Probability Distributions on Manifolds*, `arXiv:2609.25659v1` (`cs.LG`) | `HTTP 200` (HTML, 1.5 MiB, clean) | `e6acb6c361a937cdbdf45dffa7dcfd44e3eeff64e2aa293913dc12fb7932f6bf` |
| `P453` | `https://journals.aps.org/prx/pdf/10.1103/vlh4-qgrz` | Huang, Mu, von Witte, Li, Kurtz, Hung, Jeng, Rossnagel, Horstmann & Ropers (2026), *Optical Switching of Two-Dimensional Charge-Density-Wave Chirality*, *Phys. Rev. X* **16**, 041066 (`CC-BY-4.0`, pub. 2026-12-04) | `HTTP/2 200` direct PDF (`0` CAPTCHA/gate, 11 pp., 3,747,268 B) | `c00326d92f9c2696087af964ff8c1c5e8cf27b4738ac8b606022e811c922dbdf` |
| `P454` | `https://github.com/79jke/radius-three-parity` | Nikolay Zaid Kudriavtsev (`79jke`, `niko`), *A Radius-Three Solution to the Cellular Automaton Parity Problem* (`v1.1.0`, commit `5cca0557a2e932dde80534dd6ba2b028c193719d`, **MIT**, `isPrivate: false`) | `gh api` read-only (`0` bytes copied into `expedition/`, CI `Verify Lean proof` GREEN) | Commit `5cca0557a2` (40 `.lean` files, 10,543,077 B) |

---

## 2. Author-Graph & Branch Excavation (`SOP-9` + `SOP-10`)

### 2.1 `79jke` (Nikolay Zaid Kudriavtsev — "Senior Quant Researcher")
- **Target Repo (`79jke/radius-three-parity`):**
  - `private`: `false` | `visibility`: `public` | `license.spdx_id`: `MIT` | `default_branch`: `main` | `pushed_at`: `2026-12-03T22:35:48Z` | `stars`: `3` | `forks`: `0` | `open_issues_count`: `0`.
  - **Branches (`SOP-9`):** `main` (`5cca0557a2`) ONLY — `0` non-`main` branches.
  - **PRs / Issues (`SOP-9`):** `0` open/closed PRs, `0` open/closed issues.
  - **Releases:** `v1.0.0` (2026-12-03T17:39Z), `v1.0.1` (2026-12-03T20:07Z, Zenodo DOI `10.5281/zenodo.24796616`), `v1.1.0` (2026-12-03T22:35Z, added `paper/manuscript.pdf` & `paper/manuscript.tex`).
  - **CI Status:** `5/5` recent `Verify Lean proof` runs (`ubuntu-24.04`, `leanprover/lean4:v4.19.0`, `lake build`) `conclusion: success`.
- **Author Public Repos (`SOP-10`, `isPrivate == false`):**
  1. `79jke/radius-three-parity` — Lean, `MIT`, non-fork, `pushed_at: 2026-12-03`, `3` stars (primary target).
  2. `79jke/79jke.github.io` — SCSS, `MIT`, fork, `pushed_at: 2021-01-10`, `0` stars (Jekyll bio page: *"Senior Quant Researcher. Happy all the time."*).

### 2.2 `DoronHav` (Depth-1 Outbound Repo from `P452` `arXiv:2609.25659v1`)
- **Target Repo (`DoronHav/WassersteinFlowMatching`):**
  - `private`: `false` | `license.spdx_id`: `MIT` | `default_branch`: `main` (`9a90030ca7`) | `pushed_at`: `2026-08-19T21:59:18Z` | `stars`: `48` | `open_issues_count`: `1` | `open_prs`: `0`.
  - **Branches (`SOP-9` — 7 non-`main` branches audited!):**
    - `rish-proteins` (`a67e08ec8b`): **`diverged` (`ahead_by: 12`, `behind_by: 3`)** — unmerged protein torsion-angle utilities (`prot_utils.py`, `prot_figure_utils.py`, `anim_utils.py`).
    - `edward` (`e2b96103e7`): **`diverged` (`ahead_by: 3`, `behind_by: 7`)** — unmerged SCimilarity spherical training & geometry updates (`scimilarity_train.py`, `pascient_fm.py`, `utils_Geom.py`, `_utils_Transformer.py`).
    - `refactor_geom` (`ca94557197`): `behind` (`0` ahead, `55` behind).
    - `fix_timesteps` (`d4b63a4a20`): `behind` (`0` ahead, `44` behind).
    - `config_test` (`0f79824d15`): `behind` (`0` ahead, `84` behind).
    - `remove_comment` (`d8121f2bfa`): `behind` (`0` ahead, `86` behind).
    - `remove_old_code` (`d65f5faa85`): `behind` (`0` ahead, `46` behind).
- **Author Public Repos (`SOP-10`, `isPrivate == false`, 8 total):**
  - `MIT` (4): `WassersteinFlowMatching` (48★), `BuresWassersteinFlowMatching` (1★, Gaussian/Bures-Wasserstein OT flow matching — high-signal sibling!), `PyENVI`, `SpeedyPhenoGraph`.
  - `BSD-3-Clause` (1): `ecosystem-packages` (scverse registry fork).
  - `license: null` (3 — **read-only metadata only, 0 bytes copied**): `jax_dwe` (1★), `ENVI`, `doronhav.github.io`.

---

## 3. Cycle-Safe Outbound Link DAG (Depth 0 $\to$ Depth 1 $\to$ Depth 2)

```mermaid
flowchart LR
  P451["P451: arXiv:0808.2669 (Aaronson-Watrous 2008)"]
  P452["P452: arXiv:2609.25659v1 (Haviv et al. RWEFM 2026)"]
  P453["P453: PRX 16, 041066 / 10.1103/vlh4-qgrz (Huang et al. 2026)"]
  P454["P454: 79jke/radius-three-parity (MIT, Lean 4.19.0)"]

  %% Depth 1 from P451
  P451 --> D1_BCP["D1: Borodin-Cook-Pippenger 1983 (NC rational det)"]
  P451 --> D1_Deutsch["D1: Deutsch 1991 PRD 44:3197 (CTC causal consistency)"]
  P451 --> D1_Bacon["D1: Bacon 2004 PRA 70:032309 (quant-ph/0309189, fault-tolerant CTC)"]
  P451 --> D1_ABO["D1: Aharonov-Ben-Or 1997 (quant-ph/9906129, FT QEC)"]
  P451 --> D1_RSPA["D1: doi:10.1098/rspa.2008.0350 (Published VoR)"]

  %% Depth 1 from P452
  P452 --> D1_WFMRepo["D1: DoronHav/WassersteinFlowMatching (MIT, 48 stars, 8 branches)"]
  P452 --> D1_PNW["D1: Pooladian-Niles-Weed 2021 (Euclidean entropic Monge map)"]
  P452 --> D1_Pinzi["D1: Pinzi-Savare 2025 (Wasserstein continuity / superposition)"]
  P452 --> D1_CL23["D1: Chen-Lipman 2023 (Riemannian Flow Matching / biharmonic mesh)"]
  P452 --> D1_KMNIST["D1: rois-codh/kmnist (benchmark dataset)"]
  D1_WFMRepo --> D2_Rish["D2: branch rish-proteins (+12/-3, protein torsion utils)"]
  D1_WFMRepo --> D2_Edw["D2: branch edward (+3/-7, SCimilarity S^127 + utils_Geom)"]
  D1_WFMRepo --> D2_BWFM["D2: DoronHav/BuresWassersteinFlowMatching (MIT, sibling repo)"]

  %% Depth 1 from P453
  P453 --> D1_Arx2405["D1: arXiv:2405.20872v2 (preprint, Dec 2025)"]
  P453 --> D1_SM["D1: APS Supplemental 10.1103/vlh4-qgrz (LEED/DFT details)"]
  P453 --> D1_Ohta["D1: Ohta et al. 2021 PRB 104:155433 (1T-TaSe2 ring STM)"]
  P453 --> D1_Ravnik["D1: Ravnik et al. 2023 Sci. Rep. 13:19622 (STM mirrored CDW)"]
  P453 --> D1_Yin["D1: Yin-Lian-Hasan 2022 Nature 612:647 (Topological kagome)"]
  P453 --> D1_Stoj["D1: Stojchevska et al. 2014 Science 344:177 (1T-TaS2 hidden state)"]
  D1_Arx2405 --> D2_CR["D2: CrossRef VoR 10.1103/vlh4-qgrz (CC-BY-4.0, 61 refs)"]

  %% Depth 1 from P454
  P454 --> D1_Zenodo["D1: doi:10.5281/zenodo.24796616 (v1.0.1 archive)"]
  P454 --> D1_Six["D1: Nenca-Wolnik-DeBaets 2024 TCS 1021:114923 (6-cell lower bound)"]
  P454 --> D1_Betel["D1: Betel-deOliveira-Flocchini 2013 Nat. Comput. 12:323"]
  P454 --> D1_Corr["D1: Wolnik-Nenca-Balbi-DeBaets 2026 Nat. Comput. 25:27 (9-cell proof)"]
  P454 --> D1_Durh["D1: Nenca-Wolnik-Dybizbanski 2024 AUTOMATA Durham (7-cell candidate)"]
  P454 --> D1_Decade["D1: Bolt et al. 2026 EPJST 235:8817 (Gdansk CA parity survey)"]
  D1_Zenodo --> D2_Lean419["D2: leanprover/lean4:v4.19.0 (964 native_decide -> Lean.ofReduceBool)"]
  D1_Durh --> D2_Dist["D2: Exact Klein-4 Hamming distance 26/26/26 to R0/R1/R2 (30 to R3)"]
```

---

## 4. Triage Disposition Summary

| Priority | Outbound Node | Signal & Action |
|---|---|---|
| **P0** | `79jke/radius-three-parity` (`MIT`) + `D2_Lean419` | Primary breakthrough (tight width-7 CA parity proof in Lean 4); `SOP-23` upstream opportunity: eliminate `964` `native_decide` (`Lean.ofReduceBool`) on Lean 4.36.0 + bound $T_{\max}(L)$ + resolve 4th rule candidate `R3 = J ^ {21}` (DO NOT open PR/issue yet). |
| **P1** | `DoronHav/WassersteinFlowMatching` (`MIT`, `edward` & `rish-proteins` branches) + `BuresWassersteinFlowMatching` (`MIT`) | High-signal hypersphere $\mathbb{S}^{d-1}$ & Bures-Wasserstein OT implementation; directly informs `HoloSphere` / `SphereMap` / `Track S132b` exact Cayley retraction & `kill:p440` curved-OT resurrection test. |
| **P1** | `D1_BCP` (Borodin-Cook-Pippenger rational-det NC) | Directly grounds exact-$\mathbb{Q}[z]$ Abel-resolvent stationary projector in `verify_portal_prx_parity.py` with zero float64 drift. |
| **P2** | `D1_Ohta` / `D1_Yin` / `D1_Arx2405` | Confirms algebraic Eisenstein $\mathbb{Z}[\omega]$ $\Sigma 13$ $\to$ $13\times 13$ kagome reconstruction is material-family general across $1T\text{-TaS}_2$/$1T\text{-TaSe}_2$, though blocked from room-temp `OptiFab` silicon by 30 K cryogenic requirement and closed data. |
| **SKIP** | `79jke/79jke.github.io`, `DoronHav/{jax_dwe,ENVI,doronhav.github.io}`, LaTeXML/arXiv chrome links | Low technical delta or `license: null` (`0` bytes copied). |
