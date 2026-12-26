# Astra Build 8 (`PRODUCTION_SYSTEM`): Hone Hybrid Persistent-Register + Protected Spill-on-Overflow Core Curing the `D* = 9` Cliff & Dominating Joint Stack+Adversarial Regimes

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/hone#12 (feat/non-language-latent-core-deepmem) adding Arm 5 (Hybrid Persistent-Register + Protected Spill-on-Overflow Latent Core) matched at ~30K parameters that preserves 100% accuracy and >=4x speedup on clean/adversarial register and graph tasks, cures the D*=9 nested-stack cliff up to d=64, and demonstrates strict separation on a new joint adversarial-nested-stack benchmark (Task C+) where both pure CoT and pure 8-slot latent cores fail.
WHY_FRONTIER_ULTRA: Synthesizing a compact ~30K-parameter register-plus-spill architecture that keeps zero spill overhead within bounded register capacity, resists adversarial write-pollution across both resident registers and spilled frames, compiles cleanly with zero CPU Inductor graph breaks, and honestly characterizes any remaining spill/pointer-indirection obstructions requires frontier neural-architecture and systems co-design.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; directly resolves the exact D*=9 obstruction discovered in Hone PR #12 via an in-place upgrade tested against strict matched-parameter controls and a harder joint stress test.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Branch (IN-PLACE CONDENSED PR):** `[REDACTED_SECRET:unix_home_path]/Projects/hone-latent-core` on existing branch `feat/non-language-latent-core-deepmem` (`Moissanite-Labs/hone#12`). Check `gh pr view 12 --repo Moissanite-Labs/hone --json state`: if `OPEN`, push cleanly in-place to `feat/non-language-latent-core-deepmem` (do NOT open a duplicate PR!).
- **CPU-ONLY & TIGHT RAM (`< 1.5 GiB`):** Set `CUDA_VISIBLE_DEVICES=""` on ALL commands and NEVER invoke CUDA! Keep peak RAM strictly `< 1.5 GiB` and total study + 3-mode test runtime `< 150s`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`HWI-*`/`Track S*`), natural prose on commits/PR/docs.
- **Prior Baseline in This Repo (`d6428a68`):**
  - Fixed 8-slot Persistent Latent Core (`Arm 4`, `29,884` params) achieved **`100%` OOD** on Clean Registers (`A`, `6.19x` faster than CoT), Adversarial Writes (`A+`, `100%` vs `16.93%` CoT, `6.38x` faster), and Graph Chasing (`B`, `100%` vs `96.27%` CoT, `3.88x` faster),
  - **Exact Obstruction Found:** On Nested Stacks (`Task C`), fixed 8-slot latent collapsed at **`D* = 9`** (`62.76%` at `d=9`, `23.70%` across `16/32/64`) while CoT (`30,516` params) held `100%`.

## Core Scientific & Engineering Deliverables
1. **Design & Implement `Arm 5` — Hybrid Persistent-Register + Protected Spill-on-Overflow Core (~30K Matched Params):**
   - Keep the fast `M = 8` write-protected persistent latent registers resident in silicon/latent space with **ZERO spill operations** whenever active depth `<= 8` (preserving `A`, `A+`, `B` latency and FLOPs!).
   - When active nesting depth exceeds `M = 8`, trigger a **protected spill-on-overflow stack** (storing evicted frames in a write-protected append/pop spill bank that adversarial distractor writes CANNOT overwrite or forge, restoring frames cleanly on pop!).
   - Keep parameter count matched within `<= 5%` of CoT (`30,516`) and Slots (`29,884`), and keep the architecture genuinely general (not hard-coded per-task cheat logic; learned routing/readout heads trained identically across the same 3 seeds `17, 29, 43` with matched shuffled-label null controls!).

2. **Add `Task C+` (Joint Nested-Stack `d = 16/32/64` + 64 Adversarial Conflicting Distractor Writes) & Re-Run Full 5-Arm × 5-Task Matrix:**
   - **Why `Task C+` is decisive:** Pure CoT solves `C` (`100%`) but collapses on adversarial writes (`A+` `16.93%`); Pure 8-Slot Latent solves `A+` (`100%`) but collapses past `D* = 9` (`C` `23.70%`). **`Task C+` combines deep nested stacks (`d = 16, 32, 64`) WITH 64 adversarial conflicting distractor writes** so BOTH pure CoT and pure 8-Slot Latent face their failure mode simultaneously!
   - Run all 5 arms (`CoT`, `Direct`, `GRU`, `Slots-8`, `Hybrid-Spill`) across all 5 tasks (`A`, `A+`, `B`, `C`, `C+`) on `3` seeds (`17, 29, 43`) + shuffled-label nulls, reporting:
     - Exact parameter counts, FLOPs at `d=64`, median warmed batch-1 CPU `µs` at `d=64`,
     - In-distribution (`d = 2/4/6/8`) and OOD (`d = 9, 16, 32, 64`) accuracy per seed,
     - Exact spill count on `A`, `A+`, `B` (verify **`0` spills** when working depth `<= 8`!) vs `C` and `C+`.

3. **Falsifiable Kill-Gates & Honest Obstruction Check:**
   - **Gate 1 (Unified Dominance):** Does `Arm 5` achieve **`>= 95%` OOD (`d=16/32/64`)** on **ALL FIVE** tasks (`A`, `A+`, `B`, `C`, `C+`), beating CoT by `>= +50 pp` on `A+` and `C+` AND beating `Slots-8` by `>= +50 pp` on `C` and `C+`, while staying **`>= 4x` faster than CoT** on `A/A+` and `>= 3x` faster on `B`?
   - **Gate 2 (Real Architectural Limits — Honest Obstruction Test):** Test ONE harder boundary stress check (e.g., **nested spill depth `d = 128`** or **adversarial fake push/pop control tokens** or **random-access spilled frame queries**) and report honestly where `Arm 5` still incurs overhead or fails!
   - **Gate 3 (Inductor & Parity):** Verify `0` CPU Inductor graph breaks on `Arm 5` (matching eager outputs `< 1e-5`) and exact deterministic seed replay.

4. **Verification & In-Place Shipping:**
   - Run all existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), verify Lean checks remain green (`103/103` or updated), run `$HOME/.local/bin/aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Push cleanly in-place to `Moissanite-Labs/hone#12` (`feat/non-language-latent-core-deepmem`) and confirm GitHub Actions CI passes!

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B8_HONE_HYBRID_SPILL_DEC12.md` with: PR #12 commit SHA + CI run links, complete 5-arm × 5-task OOD accuracy/FLOPs/latency/spill table (highlighting `Task C+` separation and `d=9..64` recovery), honest boundary-stress obstruction findings, and 3-mode + Inductor + `audit-check` verdicts.
