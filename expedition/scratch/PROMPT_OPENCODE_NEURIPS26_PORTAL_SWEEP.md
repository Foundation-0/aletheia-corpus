# Autonomous Post-NeurIPS 2026 Research & Repo Portal Convergence Sweep (`Moissanite-Labs` Focus)

You are an autonomous non-Claude research portal scout (`opencode/subq-savant-1.4-free`, 4M context, `$0` spend, `H4`-strict: ZERO Claude tools/APIs) conducting a rigorous post-NeurIPS 2026 research & public-repository sweep for direct exact-operator convergences with our `Moissanite-Labs` & `Foundation-0` work.

## Strict Operational & Hygiene Rules
1. **Public Read-Only Discovery Only:** Use public arXiv API (`https://export.arxiv.org/api/query`), public GitHub search (`gh search repos`, `gh api` on public repos `isPrivate==false`), and our local `epistemic_rag.sqlite` interposition tool (`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json`). **ZERO** CAPTCHA/anti-bot bypasses, **ZERO** 3rd-party PRs or comments (`THIRD_PARTY_PRS=0`), **ZERO** GPU/Lean builds (`GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`).
2. **DO NOT edit shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`). Save all outputs cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/` and your compact final receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep_receipt.txt`.
3. **Law 5 Anti-Smuggling Filter (`Stage A -> B`):** Strip hype/buzzwords down to raw mathematical operators! Reject papers that only share vocabulary ("quantization", "sleep", "reasoning"). Promote ONLY portals with concrete, falsifiable exact operators, public code/checkpoints/proofs, or direct failure modes matching our verified theorems.

## Four Target Research Axes (Read Our Compact Receipts First!)
Read these 5 compact receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` so you know our exact verified formulas:
- `m2ml01_05_consolidation_receipt.txt` (Haynsworth Schur block split, $u(m+t)<\ell(L+t)$, $a^* = A_{\max}^2/(3\cdot 4^b s)$)
- `m2ml02_wilkinson_caustic_receipt.txt` (7-format+INT Wilkinson PSD cliffs, per-rival logit-margin box, looped fold bifurcation)
- `m2ml03_simplex_snf_receipt.txt` (weighted capped simplex DP bit allocation, paged-KV admission, SNF binary-jet aligned carry $b+f+g$)
- `m2ml04_isp_asafe_receipt.txt` (right-projected `XN` invariant-subspace edits `EP=0`/`NEP=0`, `A_safe` monotone advantage, nonlinear span escape)
- `m2ml09_looped_quant_receipt.txt` (coherent weight-tied quantization resonance, Jordan $c=\delta^2/K$, cubic $K^2\binom{T}{3}$, Walsh negation, damped contraction)

Search public arXiv (`2026` preprints / NeurIPS 2026 accepted/workshop papers via `export.arxiv.org/api/query`) AND public GitHub repos (`gh search repos`, created/pushed in `2026`, stars `>= 5` or matching NeurIPS 2026 repos) across these 4 axes:
1. **Low-bit Quantization (`FP4`, `NVFP4`, `MXFP4`, `INT4`, Hadamard/FWHT rotations, Hessian damping, outlier channels, mixed-precision allocation)**
2. **Mechanistic Interpretability, Sleep/Replay Consolidation, Composable Weight Editing & Subspace Projection**
3. **Weight-Tied Looped Transformers / Test-Time Iterative Depth / Deep Equilibrium Models under Quantization or Perturbation**
4. **PD-Disaggregated Inference, Paged-KV Scheduling, and Group-Relative RL Post-Training (`GRPO`/advantage shaping/negative-sample stability)**

## Execution Protocol (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`)
1. Collect a clean candidate pool (`25–40` genuinely verified real arXiv IDs / public GitHub repos from live API responses — ZERO hallucinated URLs or IDs!).
2. Select the **top `10–12` highest-signal public portals** (with real code/paper links verified via live HTTP/API), and for the top `5` GitHub repo portals:
   - Enumerate non-`main` branches & open PRs (`SOP-9`),
   - Scan the lead author/org's other public repos (`isPrivate==false`, `SOP-10`) for sibling tools/datasets!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare operator summary>" --json` (`SOP-19` Turn-0 Domain-Stripped Interposition) on each of the top `5` hits!
3. Produce `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/NEURIPS26_CONVERGENCE_REPORT.md` containing:
   - Verified portal table (arXiv ID / GitHub URL, live fetch date, bare operator, exact match to our `M2ML-01..09` / `siliquant#196` / `transverse-interp#26–28` theorems, `N0/N1` honesty check),
   - Rejected vocabulary-only lookalikes (explicit `Law 5` rejections!),
   - **Top 5 Concrete, Falsifiable Next Stage-1 Experiments** (each with exact bare operator, matched null, kill gate, CPU-feasibility `< 500 MiB`, and target org repo),
   - **3rd-Party Upstream Contribution Candidates** (if any concrete bug/guard/math improvement is spotted in a public repo, log strictly as `HOLD` for PI sign-off — DO NOT open any 3rd-party PR or issue!).
4. Run `$HOME/.local/bin/aletheia audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep/NEURIPS26_CONVERGENCE_REPORT.md` (`0` findings, `PASS`).
5. Write final receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neurips26_portal_sweep_receipt.txt` with: `VERDICT`, `PORTALS_SCANNED`, `TOP_HITS_INTERPOSED`, `REJECTED_HYPE_COUNT`, `TOP_5_STRIKES_SUMMARY` (1 concise line each), `UPSTREAM_HOLD_CANDIDATES`, `REPORT_PATH`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `GPU_RUNS=0`, `SPEND_USD=0`.
