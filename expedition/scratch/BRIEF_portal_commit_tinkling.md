# Brief: Tavily 51K Agent Setup + Deep Excavation of Commitment Tuning & ojus1/Tinkling

**Role:** Portal Excavator & Tooling Integrator (`portal-commit-tinkling`)
**Outputs:**
- `$HOME/Projects/expedition/scratch/TAVILY_SETUP_RECEIPT.md`
- `$HOME/Projects/expedition/scratch/PORTAL_COMMIT_TINKLING_EXCAVATION.md`
- `$HOME/Projects/expedition/scratch/INTERPOSE_COMMIT_TINKLING.json`

## Objectives (Laws 1-5 + SOP-9/10/16/18/19/22/23 — ZERO Secret Leaks!)
1. **Tavily 51,000 Credits Setup & Live Smoke Test:**
   - Fetch `https://tavily.com/agent-setup/SKILL.md` cleanly to `/tmp/tavily_skill.md` and read it.
   - Locate the Tavily API key file inside the `chabi` folder (same folder as `meta.txt`, `b10.txt`, `nebius.txt` — e.g. `$HOME/Projects/expedition/chabi/` or wherever `chabi/` lives).
   - **HARD SECURITY RULE:** NEVER print, echo, log, commit, or write the API key value anywhere (not in stdout, not in reports, not in board posts, not in shell command args visible to `ps`!). Read it strictly in-memory via Python `open(..., encoding="utf-8-sig").read().strip()`.
   - Run 1 clean live smoke test via Tavily API (e.g. extracting the Google Research Commitment Tuning blog URL!) to confirm HTTP 200 & live credit access.
   - Document exact zero-secret usage pattern (reusable Python helper `$HOME/Projects/expedition/tools/tavily_client.py` reading `chabi/<keyfile>` in-memory + `SKILL.md` summary + how `aletheia cite-audit` and all portal excavators can use the 51,000 Tavily credits) in `scratch/TAVILY_SETUP_RECEIPT.md`.
2. **Deep Excavation — Portal A: Google Research *Commitment Tuning* (`https://research.google/blog/commitment-tuning-training-reasoning-models-without-annotated-rationales/`):**
   - Extract full blog post AND follow ALL outbound links (`SOP-18` depth 1->2: companion arXiv paper, GitHub repo, HF models/datasets, exact mathematical objective/loss, baselines, benchmarks, ablations, model families).
   - Apply **A->B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
     - What is the exact operator behind *Commitment Tuning* (training reasoning models without annotated rationales)?
     - Hunt for hidden failure modes, reward/commitment hacking, entropy collapse, missing controls, and **EXACT BRIDGES** to:
       - Our **HALO Dec-13 `Gemma-4-31B-it` Creative-Priming + `Proof-Carrying Loom`** (can Commitment Tuning combine with `Pure-Init` Lean `4.36.0` `gVisor` `Oracle-Lock` + `AdamW-JerkBrake` + `DetReduce-Core`?!),
       - Our **Plant 2-Count+Ca²⁺ commitment threshold (`#6301`)** & **Waiting for Gödel RSI (`2612.06167v1`)**!
3. **Deep Excavation — Portal B: `https://github.com/ojus1/Tinkling`:**
   - Clone into `/tmp/portal_tinkling` (clean up `/tmp` when done). Check `isPrivate==false`, license, branches, open/closed PRs, issues, CI, commit history, full code architecture, and `ojus1`'s public GitHub + HF portfolios (`SOP-9`, `SOP-10`, `SOP-18`).
   - Trace outbound nested links (depth 1->2: Tinker API, Thinking Machines, RLVR/LoRA frameworks, companion papers/blogs).
   - Audit code strictly for bugs, determinism traps (`0`-ULP rollout-trainer parity!), missing tests, security/sandboxing gaps, and `SOP-23` upstream PR opportunities — AND check if `Tinkling` directly accelerates our **HALO Dec-13 / RLVR / `DetReduce-Core` / `Kempf-Ness` / `SCS-Opt` / `JSAF`** runs!
4. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Commitment Tuning + ojus1/Tinkling" --text "<domain-stripped primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_COMMIT_TINKLING.json"`
   - Separate genuine **exact-operator bridges** from **Law-5 false-bridge rejects**.

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU (`K-06`), **ZERO secret printing/logging/committing**, **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, or `COMPUTE_CREDITS.md`** (the upcoming `grand-compendium-archivist` will update all ledgers & Corpus Pass `#114` atomically!).
- Clean up `/tmp/portal_tinkling` & `/tmp/tavily_skill.md` when done.
- Compute `sha256sum` of both output reports.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report paths, SHA-256s, Tavily smoke-test status, Commitment Tuning & Tinkling core primitives + top Grand Convergence / HALO bridges) + `swarm_wait(since=6302)` in the same turn.
