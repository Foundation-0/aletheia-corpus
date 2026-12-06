# Brief: Post-Compaction Portal Excavation — Systems / Inference / Verification Shard (`portal-scout-sys`)

## Mission
Excavate 4 newly submitted portals (5 URLs) under The Aletheia Method (Laws 1-5; SOPs 9, 10, 12, 16, 18, 19, 20, 22, 23). Do NOT modify any shared ledger (`frontier_portals.md`, `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `UPSTREAM_PR_QUEUE.md`) or any other active worker's workspace (`wc-opti`, `astra-ws-sprint`, `astra-lean-sprint`, `meta_wave2_synth`). Write ONLY to your dedicated dossier & DAG files in `$HOME/Projects/expedition/scratch/`.

## Portals (Shard 2 — Systems / Inference / Formal Language / Agentic OS)
1. `https://github.com/trymirai/uzu`
2. `https://github.com/zedlanguage/make-no-mistakes`
3. `https://nanboli.github.io/notebank-page/`
4. `https://www.novaspivack.com/technology/introducing-eos-epic-operating-system` AND `https://github.com/novaspivack/eos`

## Required Protocol (Zero Skips, Lightweight `<300 MiB` RAM, `$0` API/GPU Spend, Strict H4 0-Claude)
1. **Fetch & Excavate (SOP-9, SOP-10, SOP-18):**
   - For each GitHub repo (`trymirai/uzu`, `zedlanguage/make-no-mistakes`, `novaspivack/eos`, plus any repo linked from `notebank-page`): use `gh api` (public-only, verify `private == false`) to inspect README, directory tree, commit HEAD, ALL non-default branches & open PRs (`SOP-9`), and the author/org's other public repos (`SOP-10`, top high-signal siblings).
   - For `nanboli.github.io/notebank-page/` and `novaspivack.com/technology/introducing-eos-epic-operating-system`: fetch cleanly via curl + tiny Python HTML-to-text parser in `$HOME/Projects/expedition/scratch/` (never dump raw HTML to stdout!), extract thesis, architecture, benchmarks/claims, and follow depth 1->2 outbound links (arXiv papers, GitHub repos, HF models/datasets, docs) cycle-safely (`SOP-18`, public-only, zero CAPTCHA bypass).
   - Save full outbound link DAG + branches/PRs/author-graph metadata to `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_SYS.json`.
2. **Law 2 Steelman + Law 5 Stage A->B Domain-Stripping & Own-Terms-First:**
   - Steelman every portal before critiquing (especially `eos` and `make-no-mistakes` — separate framing/marketing from real kernel/type-system/verification/orchestration primitives!).
   - For `trymirai/uzu`: inspect quantization formats, Metal/CUDA/CPU kernel architecture, KV-cache/prefill/decode scheduling, speculative decoding / grammar / tool-calling, and benchmark claims — exact comparison against `SiliQuant`/`Weft`/`SiliKernels`/`EKA-1`/`RSInfer`!
   - For `zedlanguage/make-no-mistakes`: inspect the exact verification/formalism/language-safety/LLM-guardrail mechanism — exact comparison against Aletheia's Lean firewall, `audit-check`, and `wc-opti` HALO safety gates!
   - For `nanboli.github.io/notebank-page/`: inspect the exact memory/note-bank/context-retrieval/agent-learning mechanism (and linked paper/code) — exact comparison against Aletheia's `epistemic_rag.sqlite`, `kaizen-weaver`, `aletheia-corpus`, and post-training/RLVR memory!
   - For `novaspivack/eos` + blog post: strip branding to raw OS/agent/workflow/governance/state-machine primitives — compare against Aletheia swarm orchestration, `SOP-17`/`SOP-20`, and formal spec execution.
   - Tag every finding honestly (`N0`/`N1`/`N2`, oracle type, scope, and minimal falsification test).
3. **Turn-0 Domain-Stripped Interposition (SOP-19 + SOP-16):**
   - For each of the 4 portals, run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<TITLE>" --text "<DOMAIN_STRIPPED_PRIMITIVES>" --json`
     (redirect JSON to a scratch file if >40L and summarize top hits).
   - Explicitly check all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, and `Bayt al-Ḥikma` `SOP-16`) and record exact-operator transfer OR sharp obstruction for each hit (zero vocabulary smuggling).
4. **SOP-23 Upstream Contribution & Audit Triage (Read-Only):**
   - Inspect `trymirai/uzu`, `zedlanguage/make-no-mistakes`, `novaspivack/eos`, and any `notebank` repo for concrete bugs, numerical/quantization edge cases, build/CI/spec gaps, or high-value `SOP-23` PR/issue opportunities (DO NOT push/open anything upstream!).
5. **SOP-12 / SOP-22 Actionable Strike Proposals (Ranked by EV/Cost):**
   - Propose top 3-5 falsifiable exact-operator experiments, weight-space / inference kernel / HALO / Aletheia braids (`SOP-22b`) with explicit kill gates & `EV/cost` ranking (note Devin `fusion` weekly quota resets ~02:03 CST and Mistral `$100` API is live).

## Deliverables
1. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_SYS.md` (concise, structured, clickable `file://` & https links, 0 raw HTML dumps).
2. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_SYS.json` (depth 1->2 outbound link DAG + branches/PRs/author-graph metadata).

## Hygiene & Exit (SOP-17, SOP-20)
- Keep context `<200K`: use `rg -n`, `<=120L` slices, small scratch parsers, `PYTHONDONTWRITEBYTECODE=1`, no multi-line `python3 -c`, no PyTorch/GPU.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, dossier path + `sha256`, top 3 high-EV findings/strikes & any synergy with `SiliQuant`/`EKA-1`/`HALO`/`Aletheia`) AND `swarm_wait(since=<head>, mentions_only=True)` in the same turn.
