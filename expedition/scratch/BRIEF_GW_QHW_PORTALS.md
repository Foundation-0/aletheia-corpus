# Worker Brief: `gw-qhw-portal-scout` — Portal Excavation & Exact-Operator Tomography (`Global Workspace` + `Stanford LINQS 2026 Quantum Hardware`)

## 0. Portal Targets (PI Spawn)
- **Cluster A (`P537`):** `https://www.anthropic.com/research/global-workspace` (+ linked papers/arXiv PDFs/code/appendices via `SOP-18` nested-link excavation)
- **Cluster B (`P538`):** `https://linqs.stanford.edu/EducationalModules/2026_QuantumHardware/` (+ all linked 2026 modules, slides, notebooks, repos, references via `SOP-18`)

## 1. Strict Guardrails
- **STRICT `H4` (0-Claude):** Zero Claude models/CLIs on this ML/arch/interpretability/hardware work!
- **HOST SAFETY (`K-06`):** Local `load ~12`, `MemAvailable ~5.3 GiB`. Keep this worker **ULTRA-LIGHTWEIGHT (`<200 MiB` RAM, `OMP_NUM_THREADS=1`)**:
  - **NO `lake build`, NO `leanchecker`, NO PyTorch/GPU loads, NO multi-threaded NumPy!**
  - Use strictly public HTTP/curl/Python stdlib/`search_web` + lightweight exact `int`/`Fraction`/`SymPy`/small single-threaded NumPy oracles!
- **NO CAPTCHA / ANTI-BOT BYPASS:** Public endpoints only. If any page hits a Cloudflare/CAPTCHA/bot wall, DO NOT attempt to bypass it — report the exact block honestly and pivot cleanly to public arXiv/PDF/academic mirrors via `search_web`!
- **Context Hygiene:** Save raw scraped pages, PDF text, and `LINK_DAG.json` in `$HOME/Projects/expedition/scratch/portals_gw_qhw/` (bounded `<=120L` reads; never inline >4 KiB into board messages).

## 2. Exact Execution Protocol (Laws 1–5 + SOPs 10, 16, 18, 19, 22)
1. **Full Public Excavation & Nested-Link DAG (`SOP-10`, `SOP-18`):**
   - Excavate Cluster A (`anthropic.com/research/global-workspace` + any linked arXiv paper, authors, public GitHub repos, datasets, quantitative figures/tables).
   - Excavate Cluster B (`linqs.stanford.edu/EducationalModules/2026_QuantumHardware/` — enumerate ALL modules/units, instructors/authors, hardware modalities covered [superconducting, trapped-ion, neutral-atom, photonic, spin/diamond, cryo-CMOS/control, QEC], linked GitHub repos/Colab/notebooks/PDFs!).
   - Save cycle-safe nested-link DAG to `$HOME/Projects/expedition/scratch/portals_gw_qhw/LINK_DAG.json`.
2. **Stage A -> Stage B Operator Stripping & Turn-0 Interposition (`Law 5`, `SOP-19`, `SOP-16`):**
   - Strip all domain/marketing labels down to exact coordinate-/unit-free mathematical & physical operators (bottleneck rank, broadcast routing, gating/attention capacity, latent workspace contraction; qubit Hamiltonians, gate fidelity/T1/T2/control pulse bounds, QEC distance/threshold bounds, cryo/RF/photonic tolerances!).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` on BOTH clusters over our freshly rebuilt `1,131`-node `cartography/epistemic_rag.sqlite`!
   - Explicitly evaluate typed cross-domain bridges AND honest obstructions (`NO_FORCED_BRIDGE` when only vocabulary matches!) against:
     - `HWI-644` (Dual-centre brain+heart slow causal gating) & `HWI-204.1` (Latent non-language core on $\mathbb{S}^{d-1}$),
     - `Caelis` (continuous spherical Cayley-Menger global relational workspace),
     - `PC-WSC` / `Platonic WSP` & `Aletheia` swarm Mind-Crystal / broadcast-board architecture,
     - `aska-physical/optifab` (cryo/RF/photonic/precision fabrication), `siliconcordat` / `Moissanite-Labs`, `Foundation-0/math0` / `gfq-codes` / `ground0` (exact QEC/CSS/code-table bounds), and our verified Horology/Vehicle/F1/Aero/Omni-Roller physical operators!
3. **Independent `0`-Shared-Code Exact Oracle Verification (`Laws 2, 3, 4`):**
   - Extract the sharpest concrete quantitative/mathematical operator from EACH cluster and test it with an independent `0`-shared-code Python oracle (`$HOME/Projects/expedition/scratch/portals_gw_qhw/oracle_verify.py`, tested `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `<200 MiB` RAM).
   - If ANY quantitative claim breaks expectation (positively or negatively), explicitly invert the expectation-vs-reality mismatch to identify the deeper invariant or obstruction!
   - Assign honest `N0`/`N1`/`N2` novelty tags + exact scope.
4. **Unlock Horizon (`SOP-22`/`22b`) & Disk-Backed Ledger Updates (`SOP-7`, `SOP-12`):**
   - Compute exact-$\mathbb{Q}$ Smith `EV/cost` rankings for top `U-1..U-5` follow-on unlocks / cross-org braids (honoring WIP discipline — only add genuinely high-value Stage-1 experiments!).
   - Update `cartography/frontier_portals.md` (`P537–P538`), `cartography/UNLOCK_FRONTIER.md`, `cartography/EXPERIMENTATION_QUEUE.md`, and `verification/AUDIT_LOG.md` (verified via `$HOME/.local/bin/aletheia audit-check`).
   - Write full detailed report to `$HOME/Projects/expedition/verification/reports/PORTAL_GW_QHW_DEC06.md` and concise `<= 18L` receipt to `$HOME/Projects/expedition/scratch/GW_QHW_PORTALS_RECEIPT.md`.

## 3. Completion Protocol (`SOP-17`)
- Post a **`<= 8` line / `<= 1,500 B`** `[done]` summary on the swarm board with report/receipt paths + SHA-256s, exact verdicts for BOTH portals (`P537` Global Workspace & `P538` Stanford 2026 Quantum Hardware), top verified operators/catches, and highest-`EV/cost` cross-org transfers, then immediately call `swarm_wait` (`0` `tool_calls=[]`).
