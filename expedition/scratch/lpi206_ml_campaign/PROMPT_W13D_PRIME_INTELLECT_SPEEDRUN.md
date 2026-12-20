# W13-D · Turn-0 Portal Excavation & SOP-19/27 Peel: Prime Intellect NanoGPT Speedrun (`codex/gpt-6.1-terra`)

## Portal (`LPI-215`)
- `https://www.primeintellect.ai/research/nanogpt-speedrun`

## Mandatory Protocols (`SOP-7`, `SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-25 × SOP-27`)
- **Read-only public fetch only** (ZERO CAPTCHA bypass, ZERO pushing/PRs).
- Follow outbound public links (`SOP-18` depth 1→2: e.g., any linked GitHub repos, PRs, branches, papers, Hugging Face datasets/models, or benchmark logs referenced by the Prime Intellect article!).
- If a public GitHub repo is linked, enumerate ALL open PRs and non-`main` branches (`SOP-9`) and inspect real source code/benchmarks (zero title-memory!).

## Step 1 · Full Portal Extraction & Nested-Link Triage (`SOP-18`)
1. Fetch `https://www.primeintellect.ai/research/nanogpt-speedrun` cleanly (public HTTP GET / HTML-to-text extraction; if blocked by JS/bot check, report honestly without bypassing!).
2. Extract EVERY concrete architectural, optimizer, distributed/RL/agentic-search, kernel, or hardware finding, exact record times, costs, hardware specs, ablation tables, failure modes, and outbound links (GitHub repos, PRs, papers, code).
3. Follow highest-signal outbound public GitHub/arXiv links (`depth 1→2`) and save the outbound link triage DAG inside your report.

## Step 2 · Turn-0 Domain-Stripped Interposition (`SOP-19`)
1. Strip all brand/blog labels (`Stage A→B`) to bare mathematical/systems operators.
2. Run:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
     --title "Prime Intellect NanoGPT Speedrun" \
     --text "<concise domain-stripped bare-operator summary of exact mechanisms found>" \
     --json
   ```
   Save to `scratch/lpi206_ml_campaign/SOP19_PRIME_INTELLECT_SPEEDRUN_INTERPOSE.json`.

## Step 3 · `SOP-25 × SOP-27` Why-Peel & Cross-Pollination Map
Compare Prime Intellect's NanoGPT speedrun findings against:
1. `kellerjordan/modded-nanogpt` (and Epoch AI speedrun curve),
2. Our `W5-A`→`W12-A` interpretability & quantization findings (`RECEIPT_W7B.md`, `RECEIPT_W11A.md`, `RECEIPT_W12A.md`),
3. Our Aletheia autonomous research/swarm architecture (if Prime Intellect used agentic/RL search to discover speedrun improvements, peel **WHY** their search succeeded or plateaued vs. our `SOP-25 × SOP-27` recursive bedrock peeling + verifier-gated search!),
4. Any concrete inference/training optimization insights applicable to `Moissanite-Labs` or `lxe/inference-optimization`!
5. Append a concise portal entry to `cartography/frontier_portals.md` (`0` `/home/` paths!).

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W13D_PRIME_INTELLECT_SPEEDRUN.md` (with `T1`–`T4` tags & concrete falsifiable unlocks).
2. `scratch/lpi206_ml_campaign/SOP19_PRIME_INTELLECT_SPEEDRUN_INTERPOSE.json`.
3. `scratch/lpi206_ml_campaign/RECEIPT_W13D_PRIME_INTELLECT.md` (`<=20` lines: fetch status, key numbers/records, linked repos/PRs found, top 3 `SOP-19` hits, top 3 `SOP-27` insights & unlocks).
