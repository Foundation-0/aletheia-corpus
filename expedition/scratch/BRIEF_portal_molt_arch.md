# Brief: Deep Portal Excavation — MoL Transformer (Local Folder + hustvl/MoLT + 2611.34923 + 2612.04487v1)

**Role:** Architecture & Silicon/Systems Excavator (`portal-molt-arch`)
**Target Portals:**
1. Local portal folder: `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-02/MoL transformer/` (read ALL text/md/pdf/py/json files cleanly via bounded slices / Python PDF extractor — Law 1 live portal!)
2. `https://github.com/hustvl/MoLT`
3. `https://arxiv.org/pdf/2611.34923`
4. `https://arxiv.org/html/2612.04487v1`

**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_MOLT_ARCH_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_MOLT_ARCH.json`

## Objectives (Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Full Multi-Source Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-02/MoL transformer/` first (list files, read notes/transcripts/PDFs/code — capture any PI/peer insights inside!).
   - Clone `https://github.com/hustvl/MoLT` into `/tmp/portal_molt` (clean up `/tmp` when done). Check `isPrivate==false`, license, branches, open PRs, issues, CI, model/kernel code, training/inference scripts, and `hustvl` sibling repos/HF checkpoints.
   - Fetch `https://arxiv.org/pdf/2611.34923` (extract text cleanly via Python `pypdf`/`fitz`/`pdftotext` into `/tmp/portal_molt_papers/`) AND `https://arxiv.org/html/2612.04487v1` (parse HTML cleanly). Note exact relationship between `2611.34923`, `hustvl/MoLT`, local `MoL transformer/`, and `2612.04487v1`!
   - Trace outbound nested links (depth 1->2: HF weights, companion repos, benchmarks). Save link DAG.
2. **A->B Polymerized Technical & Hardware Audit (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
   - Document exact architectural equations, routing/memory/attention/layer operators, complexity, scaling curves, baselines, and real kernel/hardware bottlenecks on `H100`/`H200`/`Blackwell sm_120`.
   - Hunt for **real flaws, hidden costs, missing controls, gauge symmetries, non-determinism traps, or quantization/KV-cache failure modes**!
   - Check direct **Neo-Lab Moonshot Bridges**:
     - Does `MoLT` / `2611.34923` / `2612.04487v1` collide with our **`M5 DetReduce-KV`** (Bit-Exact RL Rollout-Trainer Parity / Split-KV / TP / MoE determinism), **`M1 SiliCert`** (`bent_4`/`NVFP4` Blackwell `sm_120` kernels), **`M6 Hodge-MoE`** (curl-free Sinkhorn routing), **`GaugeShadow`/`W(M)`** (`G_free` gauge symmetry / routing collapse), or **`M3 Aletheia-Loom`**?
     - Can we run a fast, killer, falsifiable experiment on Brev `sm_120` (`$89.72`) or Modal (`$14.34`) or CPU (`$0`) that strictly dominates or repairs a core bottleneck here?
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "MoLT + 2611.34923 + 2612.04487v1" --text "<domain-stripped primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_MOLT_ARCH.json"`
   - Separate genuine **exact-operator bridges** from **Law-5 false-bridge rejects** (zero vocabulary smuggling!).

## Constraints
- Stay `<240K` context (`<=120L` slices, no huge raw dumps), zero GPU touch (`K-06`), clean up `/tmp/portal_molt*` when done.
- Do NOT leak host paths in any public-facing draft snippets.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_MOLT_ARCH_EXCAVATION.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, core primitives of all 4 sources, top Neo-Lab bridges/catches, and top action) + `swarm_wait(since=6269)` in the same turn.
