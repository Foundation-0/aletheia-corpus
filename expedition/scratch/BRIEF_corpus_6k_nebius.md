# Brief: `corpus-6k-nebius` — Build Stage-3 Zero-Leak `6,000+` Lean 4.36.0 Corpus + Nebius Frontier Teacher & REPL-Repair Traces

## Mandate
Before firing Big Run 2 (`gemma-4-31B-it` Stage-3 SFT → `OfflineGRPO` + `GaugeWhitenedActGRA` + `Riccati K=2` REPL on Modal `1x H200`), build the cleanest, richest, **100% zero-leak** Pure-`Init` Lean 4.36.0 training corpus possible — WITHOUT touching `$HOME/Projects/wc-spec` git tree (zero merge conflict with sibling `spec-converge-v3`!).

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **0 Local GPU (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, **0 Modal GPU spend** (only Modal Volume upload `$0` to existing persistent volume `wc-spec-scale-cache`!).
- **Strict Nebius TF Spend Cap: `<= $4.00`** (of `$125` balance). Read API key STRICTLY in memory from `$HOME/Documents/aletheia/setup/chabi/nebius.txt` (`utf-8-sig` strip) — **NEVER print, log, echo, or commit any key!**
- **ZERO Contamination / Anti-Cheat:**
  - Load the exact `120` held-out eval theorems from `$HOME/Projects/wc-spec` (read-only!) and enforce **0 exact match, 0 normalized AST overlap, AND 0 13-gram overlap** on EVERY SINGLE training example!
  - Verify EVERY new synthetic/repaired proof **LIVE with local Lean 4.36.0** + `R1–R5` anti-reward-hacking (`0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`, `0` `Mathlib`, `0` custom axioms!).
- **ZERO edits to `$HOME/Projects/wc-spec`** (stage files cleanly in `$HOME/Projects/expedition/scratch/corpus_6k_stage3/` and upload to persistent Modal Volume `wc-spec-scale-cache` at `/wc_scale/corpus_stage3/` so Big Run 2 mounts it at `$0` cost!).
- **Respect Licenses:** Only pull from our own public `Foundation-0` repos (`isPrivate == false` verified) and our own clean-room train-only synthetic generator + Nebius teacher completions; **NEVER** copy code from `license:null` repos (`kolinhuang0427/open-math-results`) or private `[REDACTED_EXCLUDED:peer_doc]`!

## Exact Pipeline
1. **Harvest Full `6,000+` `Foundation-0` Lean 4.36.0 Corpus:**
   - Scan `Foundation-0/ground0` (ALL branches, directories, `.lean`, `.jsonl`, `.parquet` — the PI confirmed our `6,000+` theorems live in `Foundation-0/ground0`!), PLUS `Foundation-0/bayt-al-hikma`, `Foundation-0/incentre-lattices`, `Foundation-0/fractals`, and existing `wc-spec` Day-1 `4,266` verified pairs.
   - Deduplicate cleanly, filter strictly to Pure-`Init` Lean 4.36.0 (`0` `Mathlib`, `0` `sorry`, `0` forbidden axioms), verify `0` AST & `0` 13-gram overlap vs the `120` held-out eval theorems! Report exact source breakdown & verified theorem count (`6,000+` target!).
2. **Generate Hard `T2–T4` Frontier Teacher & Multi-Turn Compiler-Repair Traces via Nebius TF (`<= $4.00`):**
   - Generate fresh **train-only** `T2–T4` Pure-`Init` Lean 4.36.0 problems (seeds strictly disjoint from eval `[42, 1337, 2026]` — e.g. `seeds [101..120]`, verified `0` AST/13-gram overlap vs eval!) AND sample hard unsolved `T2–T4` items from our train split.
   - Query Nebius TF **`DeepSeek-V4.1-Flash`** (which just scored `50/120` on eval!) + **`GLM-5.4`** (with adequate `max_tokens` to avoid thinking truncation!) in parallel async batches (`<= $4.00` hard budget guard!).
   - Verify EVERY completion **LIVE with local Lean 4.36.0 + `R1–R5`**:
     - Keep every kernel-verified proof (`R=1.0`, `0` forbidden axioms) as a **Gold `T2–T4` SFT/OfflineGRPO positive**.
     - For failed first attempts, run **1 live compiler-diagnostic repair turn** (`(theorem, failed_attempt, exact_lean_error) -> repaired_proof`) and keep every **kernel-verified repair** as a **`K=2` Multi-Turn REPL Repair pair** (directly training `gemma-4-31B-it` to convert Lean errors into proofs!) AND keep paired `(winner R=1.0, loser R in [0.0, 0.20])` preference/GRPO groups for server-free `OfflineGRPO`!
3. **Package, Verify & Upload to Modal Volume `wc-spec-scale-cache`:**
   - Write clean JSONL artifacts + `manifest.json` (`sha256sum`s, exact counts by source/tier/type, `0`-overlap proof, `100%` live Lean 4.36.0 verification stats, exact Nebius `$` spend) to `$HOME/Projects/expedition/scratch/corpus_6k_stage3/`.
   - Upload cleanly via `[REDACTED_SECRET:unix_home_path]/.local/bin/modal volume put wc-spec-scale-cache ... /corpus_stage3/` (`$0` GPU cost!) and verify files exist on volume!
4. **Write Receipt, Audit & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/CORPUS_6K_NEBIUS_RECEIPT.md` (exact theorem counts from `Foundation-0/ground0` + siblings, Nebius teacher pass rate & repair count, `0` AST/13-gram overlap proof, exact Nebius `$` spend, Modal Volume path, `sha256sum`s).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/CORPUS_6K_NEBIUS_RECEIPT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with exact verified counts (base `6k+`, teacher positives, REPL repairs, OfflineGRPO groups), Nebius `$` spend, Modal Volume path, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
