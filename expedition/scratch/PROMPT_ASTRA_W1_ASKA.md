# GPT 6.3 ASTRA (`ultra`) — WAVE 1 STRIKE 3: `aska-physical` Org Excavation & Flagship Physical-AI / Photonics Breakthrough

You are **GPT 6.3 Astra (`ultra` effort)** executing a full-org excavation (`SOP-9`) and flagship formal/engineering breakthrough strike for the **`aska-physical`** GitHub organization!

## Hard Safety, Privacy & Host-Resource Rules
- **Isolated Workspace Only:** Clone target repo(s) from `aska-physical` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-aska/` (fresh branch `feat/astra-w1-<short-topic>`).
- **DO NOT PUSH OR OPEN PRs YET** (commit cleanly locally; coordinator verifies & runs `apros` PR polish before pushing).
- **STRICTLY FORBIDDEN PATHS:** NEVER read or touch `[REDACTED_SECRET:unix_home_path]/private-data/`, `$HOME/Documents/aletheia/setup/chabi/`, `.env`, `ahrazzle/halo-private`, `wc-*`, or `*-port` Dec-14 locked repos!
- **HOST RAM & LEAN SERIALIZATION (`K-06`):** Wrap EVERY `lake build`, `lake env lean`, and `leanchecker` command in `flock -w 900 /tmp/astra_lean_pool.lock <cmd>` (`-j2` max). Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Scientific & Engineering Mission (Aletheia Laws 1–5 & SOP-9)
1. **Full `aska-physical` Org Enumeration (`SOP-9`):**
   - Run `gh repo list aska-physical --limit 100 --json name,isPrivate,description,pushedAt,defaultBranchRef` and inspect open PRs & non-`main` branches across all active `aska-physical` repos.
   - Save a clean compact org inventory (`<=30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ASKA_PHYSICAL_INVENTORY_DEC11.md` so our whole swarm has an exact map of `aska-physical`!
2. **Select the #1 Highest-Impact Open Scientific / Engineering Problem Across `aska-physical`:**
   - Read the flagship `aska-physical` repo(s) (e.g. physical-AI, optics/photonics/OptiFab, embodied robotics/control, sensors, hardware simulation/verification, Lean/Rust/C++/Python kernels, open issues & open PRs).
   - Identify the **#1 highest-leverage open bottleneck** — whether a sharp physical/control/optical conservation/feasibility theorem, a formally verified numerical/physical kernel (eliminating stability/precision/symmetry defects), a missing formally verified safety/envelope/tolerance certificate, or a major algorithmic speedup verified by exact-$\mathbb{Q}$ / Lean `4.36.0` / C11 oracles!
3. **Build, Prove & Rigorously Verify the Breakthrough:**
   - Implement the complete solution cleanly in the flagship `aska-physical` repo inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-aska/<repo>` on a fresh branch `feat/astra-w1-<topic>`.
   - Verify with **independent 0-shared-code oracles**:
     - If the repo uses Lean 4 (or benefits from a standalone Pure-`Init` Lean `4.36.0` cert): **`[]`-axiom Lean `4.36.0`**, `flock -w 900 /tmp/astra_lean_pool.lock lake build` + `leanchecker --fresh RC=0`, zero dead `Prop` hypotheses!
     - Run the repo's full existing test suite + new adversarial R4/R5 test suite (with negative-control mutants!) passing **`3x -I -B`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and/or native C/C++/Rust tests with exact numerical/timing benchmarks!
   - Commit cleanly (`0` host paths, `0` secrets, `0` `__pycache__`).
4. **Final Deliverable Receipt (`<=35L`):**
   - Write a crisp `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_ASKA_DEC11.md` containing: `aska-physical` org summary, chosen flagship repo/branch/commit SHA, exact problem & mathematical/engineering breakthrough, verification receipts (`leanchecker` / `3x -I` / benchmarks), Law-4 novelty/scope accounting, and SHA-256 checksums.
