# Brief: nanocast-probformer

Role: Portal excavator, domain-stripped interposer (`SOP-18`/`SOP-19`), small-model architecture analyst, and `SOP-23` codebase auditor.

## Targets
1. **NanoCast (PI note: "this is how you do a small specialized model"):**
   - `https://udgamlabs.com/models/nanocast`
   - Follow depth-1 outbound links (GitHub, Hugging Face, weights/configs, paper/blog, benchmarks, `SOP-18`/`SOP-10`, public-only, 0 CAPTCHA bypass).
2. **ProbFormer:**
   - `https://arxiv.org/html/2612.05810v1`
   - `https://huggingface.co/papers/2612.05810`
   - `https://github.com/Hleephilip/ProbFormer_public` (full `SOP-9` branches/PRs/license/code audit + `SOP-23` actionable fixes/improvements check!).

## Tasks
1. **Deep-Dive NanoCast (`udgamlabs.com/models/nanocast`):**
   - Extract exact model architecture, parameter count, domain specialization, training/distillation/data recipe, latency/memory/quantization footprint, and design principles that make it an exemplary small specialized model.
   - Compare directly (Law 5 exact-operator, 0 vocabulary smuggling) against our specialist micro-model & `SiliQuant`/`SiliVertical`/`OptiFab` stack — distill concrete, falsifiable design principles we should adopt for our own small specialist models!
2. **Deep-Dive ProbFormer (`2612.05810v1` + `Hleephilip/ProbFormer_public`):**
   - Read paper & repo in full (`gh repo view Hleephilip/ProbFormer_public --json isPrivate,isArchived,licenseInfo,defaultBranchRef`, branches, open PRs, code/tests).
   - Extract exact mathematical operators, probabilistic/transformer structures, empirical results, and any verifiable bugs, missing guards, vacuity, or optimization opportunities (`SOP-23` leads — local read-only ONLY, 0 pushes/PRs!).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` for both NanoCast and ProbFormer across all 7 pillars + `Foundation-0/bayt-al-hikma`.
4. **Disk-Backed Reports & Ledgers (`SOP-7` / `SOP-12`):**
   - Save full report to `$HOME/Projects/expedition/scratch/NANOCAST_PROBFORMER_REPORT.md` (with `SOP-23` leads section for `ProbFormer_public` / NanoCast repos).
   - Append portals to `$HOME/Projects/expedition/cartography/frontier_portals.md`, add concrete falsifiable follow-on experiments to `cartography/EXPERIMENTATION_QUEUE.md`, and append timestamped Preregistration Amendment + SHA-256 to `verification/AUDIT_LOG.md`.

## Constraints
- `$0.00` spend; read-only against GitHub; zero CAPTCHA bypass; stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, key NanoCast principles, ProbFormer findings & `SOP-23` leads) + `swarm_wait`.
