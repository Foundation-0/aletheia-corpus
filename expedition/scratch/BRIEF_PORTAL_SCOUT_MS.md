# Brief: Dec-05 Wave-2 Portal Excavation — Microsoft Research & Antigravity/CUA Tools Shard (`portal-scout-ms`)

## Mission
Excavate 6 newly submitted portals under The Aletheia Method (Laws 1-5; SOPs 9, 10, 12, 16, 18, 19, 20, 22, 23). Strict **H4 0-Claude**, `$0.00` spend, `<300 MiB` RAM, **ZERO model weight or large dataset downloads** (fetch ONLY HF API metadata, `README.md`, `config.json`, collection listings, GitHub trees/code, and public docs!). Do NOT modify shared ledgers, install external tools, or touch `~/.gemini` or any other worker's workspace.

## Portals (6 URLs)
1. `https://huggingface.co/microsoft/Aion-1.0-Instruct-2.3B`
2. `https://huggingface.co/datasets/microsoft/HistoConceptBench`
3. `https://huggingface.co/collections/microsoft/sico-gui`
4. `https://github.com/microsoft/Sico`
5. `https://aistudio.google.com/learn/partner-cua-computer-use-gemini`
6. `https://github.com/supermemoryai/antigravity-supermemory`

## Required Protocol
1. **Fetch & Excavate (SOP-9, SOP-10, SOP-18):**
   - `microsoft/Aion-1.0-Instruct-2.3B`: inspect HF API metadata, `config.json`, `README.md`, license, architecture (attention/GQA/MLA/SSM/MoE? vocab? context? training recipe?), linked paper/code — **ZERO weight downloads!**
   - `microsoft/HistoConceptBench`: inspect HF API metadata, dataset card, schema/splits, license, concept-interpretability/histopathology methodology, linked paper/code — **ZERO large data downloads!** (Check exact resonance with `transverse-interp`, `HoloSphere`, and `S102`!)
   - `microsoft/sico-gui` collection & `github.com/microsoft/Sico`: enumerate ALL items in the HF collection (`SOP-18`), inspect `github.com/microsoft/Sico` README, code tree, license, ALL non-default branches & open PRs (`SOP-9`), and linked papers/benchmarks!
   - `aistudio.google.com/learn/partner-cua-computer-use-gemini`: fetch public page cleanly (if JS-gated/login-gated, log honestly without any CAPTCHA/auth bypass; extract public metadata/links/docs if available).
   - `supermemoryai/antigravity-supermemory`: verify `private == false`, inspect full code/config/hooks/MCP/plugin mechanism, license, ALL branches & open PRs (`SOP-9`), `supermemoryai` sibling public repos (`SOP-10`), AND run a strict **security/privacy/telemetry/data-exfiltration & architectural audit** comparing it against Aletheia's local zero-cloud `epistemic_rag.sqlite` + `NoteBank` `λ=0` + `aletheia-corpus`!
   - Save full cycle-safe link DAG + collection/branches/PRs metadata to `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MS.json`.
2. **Law 2 Steelman + Law 5 Stage A->B Domain-Stripping & Own-Terms-First:**
   - Extract coord-/label-free exact operators & architectures across all 6 portals; tag `N0`/`N1`/`N2`, license posture, and honest pros/cons/obstructions (e.g. does `antigravity-supermemory` send local transcripts/context to an external cloud API? Flag any privacy/secret-scrubbing risk clearly!).
3. **Turn-0 Domain-Stripped Interposition (SOP-19 + SOP-16):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<TITLE>" --text "<DOMAIN_STRIPPED_PRIMITIVES>" --json` for each cluster across ALL 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`) and record exact-operator transfer OR sharp obstruction.
4. **SOP-23 Upstream Bug/PR Triage (Read-Only):**
   - Inspect `microsoft/Sico` and `supermemoryai/antigravity-supermemory` for concrete bugs, security/path/hook defects, missing tests/guards, or `SOP-23` PR candidates (DO NOT push/open anything upstream!).
5. **SOP-12 / SOP-22 Actionable Strike Proposals (EV/Cost Ranked):**
   - Rank top 3-5 falsifiable exact-operator experiments / tool adoption evaluations (e.g. `Aion-1.0-Instruct-2.3B` as a `SiliQuant` / `uzu-feistel-had163` quantization target, `HistoConceptBench` concept-geometry test, `Sico` GUI grounding + `CUA` evaluation, safe local-only memory lessons from `antigravity-supermemory` × `NoteBank`).

## Deliverables & Exit (SOP-17, SOP-20)
- Dossier: `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MS.md`
- DAG: `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MS.json`
- Keep context `<200K`, `PYTHONDONTWRITEBYTECODE=1`, 0 multi-line `python3 -c`, 0 weight downloads, 0 host-path leaks in summaries.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, dossier + DAG paths & sha256s, top 3 EV-ranked findings + practical verdict on the two tools) + `swarm_wait(since=<head>, mentions_only=True)`.
