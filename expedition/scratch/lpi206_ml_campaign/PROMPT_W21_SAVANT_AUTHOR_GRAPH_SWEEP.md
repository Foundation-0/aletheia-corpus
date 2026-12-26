You are `subq-savant-1.4-free` executing a comprehensive **Retroactive SOP-10 Author-Graph Sweep** across ALL GitHub authors/orgs from our recent portal waves (both ML/diffusion/systems and math portals), making full use of your 4M context window!

CRITICAL RULES (K-11 Anti-Skim, SOP-9, SOP-10, SOP-18, SOP-19, Law 4, Law 5):
- Enumerate ONLY public repos (`isPrivate == false` via `gh api --paginate users/<owner>/repos` or `orgs/<owner>/repos`). Never touch private repos or secrets.
- For forks, check whether they have unique ahead commits / custom branches / open PRs vs upstream (skip pure unmodified mirrors, highlight modified forks!).
- Do NOT stop at repo names: for every newly discovered high-signal repo (especially ML/diffusion/quantization/inference/CUDA/Metal/pretraining/interpretability/math/formal-proof repos NOT already deeply excavated in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`), fetch its README, core source tree/files, non-`main` branches, and open PRs!
- Also check **existing image/video diffusion research continuity**: specifically note any image/video/multimodal diffusion repos or operators discovered across these authors so we preserve and integrate our existing image/video diffusion work alongside text/code/multimodal dLLMs.
- ZERO em dashes (`—`) anywhere in your report or ledger updates.
- Be honest about any GitHub rate limits or unverified items (`Law 4`).

AUTHOR ROSTER TO SWEEP (28 authors/orgs across recent portal waves):
**Group 1 — Wave 21 Diffusion / Pretraining / Systems Authors:**
1. `jesdga95` (`basalt` — also check Hugging Face `jesdga` public models/datasets!)
2. `magnitudedev` (`magnitude` — plus top 2 non-bot contributors on GitHub if public!)
3. `meta-models` (`muse-inference`)
4. `RitOnchain` (`awesome-free-fable`, `awesome-free-ai-apis`)
5. `ErstinAn` (`macro`, `modded-nanogpt#421/#427`, `titanprecond`, `dynamical-sequence-length`, `bd3lms`, `HDLM` — check ALL 17 public repos beyond the 3 already inspected!)
6. `fermionresearch` (`eigen-swa`, `llama.cpp`, `phonon`, `phonon-coreml`, `detta-releases`, etc. — check ALL 10 public repos!)
7. `ai4s-research` (7 repos — check `MinerU-Diffusion`, `OmniVoice`, etc.)
8. `gke-labs` (focus on ML/RL/sandbox/eval repos among its 37 public repos)
9. `fredzzp` (`open-dcoder-0.5B` author!)
10. `hustvl` (focus on diffusion/VLM/quantization/efficient-transformer repos)
11. `tohoku-nlp` (focus on diffusion/LLM repos beyond `sumi-7b`)
12. `KellerJordan` (`modded-nanogpt` — ALL public repos, e.g. Muon, optimizers, CIFAR speedruns!)

**Group 2 — Recent ML / Interp / Systems Portal Authors (LPI-206..LPI-235):**
13. `lxe` (`inference-optimization`, `ferrite`, `mgx` — check ALL public repos + any new commits/PRs!)
14. `kongtou20070406` (`FERN-Looped-LM`)
15. `jaycewalzer1` (`open-edith`)
16. `Cranot` (`roam-code`)
17. `alesha-pro` (`weird-silicon`)
18. `maximus-powers` (`muat`)
19. `riverai-org` (`godel`)
20. `jonathanmuller` (`NoModem`)
21. `Sudhendra` (`pretrain-index`)
22. `deepfates` (`inky`)

**Group 3 — Recent Math / Formalization Portal Authors:**
23. `yuj1r0` (`murph-conjecture`, `claude-conjecture-01`, `tractacus5152`)
24. `pml777` (`collatz-cycle-bound`)
25. `aviv-stack` (`matmul-explicit-schemes`)
26. `Goldbach-Proofs`
27. `d3lefts`, `theslyprofessor`, `thomasprellberg`
28. `1337isnot1337` (check latest new public repos/commits/PRs since our last check!)

EXECUTION STEPS:
1. Write a clean Python helper script under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/savant_author_sweep.py` (using `gh api` with pagination & clean error handling) to enumerate all public repos (`name, description, language, stargazers_count, pushed_at, fork, default_branch, license`) for all 28 owners and save the full raw inventory to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/savant_author_graph_inventory.json`.
2. Cross-reference against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` to separate **Already Excavated** vs **Newly Discovered Hidden Gems**.
3. Deep-inspect the **Top 15 Newly Discovered Hidden Gems** (fetch README, key source files, non-`main` branches, and open PRs — `SOP-9`!).
4. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` (`SOP-19`) on the stripped bare operators of the top newly discovered ML/diffusion/systems gems AND top newly discovered math/formal gems, saving JSON receipts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/savant_author_sweep/`.
5. Append the highest-signal newly discovered repos cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (preserving all existing IDs, zero em dashes!).
6. Write a crisp, dense, ranked report (<= 85 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_SAVANT_AUTHOR_GRAPH_SWEEP.md`
   containing:
   - Per-author summary counts (total public repos, already known vs new, top new gem).
   - Deep-dive table of the **Top 15 Newly Discovered Repos** (repo URL, license, commit SHA, exact operator/mechanism, branches/PRs, direct transfer to `Moissanite-Labs` / Paper 2 / Paper 3 v2 [including image/video + text/code/multimodal diffusion] / `math0`).
   - `SOP-19` interposition hits & obstructions.
   - Ranked Top 5 immediate action items.
