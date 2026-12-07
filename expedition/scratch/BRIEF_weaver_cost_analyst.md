# Worker Brief: `weaver-cost-analyst` ($0.00 Cost & Token-Density Analysis for Cross-Repo Convergence Weaving)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. **HARD BUDGET CAP: `$0.00` spent** (DO NOT send any paid LLM prompts — strictly local disk/metadata/pricing inspection + `META_CAPABILITY_PROBE.md` / public pricing check!). Zero secret printing/logging!

## Goal (PI Request 2026-12-03 14:35 CST)
Evaluate whether ultra-long-context **cross-repo convergence weaving** across `aletheia`, `cave-expedition`, `continuum`, `spliceware`, `SiliStack`, `bayt-al-hikma`, other `Foundation-0` repos, `siliconcordat`, and `Moissanite-Labs` can produce genuinely novel theorem/operator syntheses **without burning through credits in a few runs**.

## Exact Work Packages (`$0.00` spend!)
1. **Inventory & Exact Token Sizing (Local Disk + Org Metadata):**
   - Locate every named repo/directory across `$HOME/Projects/` (and `gh repo list Foundation-0 / Moissanite-Labs / siliconcordat` metadata only — do NOT clone huge repos blindly!):
     - `aletheia` / `expedition` (`cartography/`, `studies/`, `UNIFIED_OPERATOR_ATLAS.md`, `784` Lean theorems)
     - `cave-expedition`, `continuum`, `spliceware`
     - `SiliStack` (`SiliQuant`, `Weft`, `HoloSphere`, `SiliKernels`, `SiliSense`, `wc-opti`, `wc-spec`)
     - `Foundation-0/bayt-al-hikma`, `Foundation-0/fractals`, `Foundation-0/incentre-lattices`, other `Foundation-0` repos
     - `Moissanite-Labs/*` (`exo`, `weft-loom`, `abios`, `heedle`, `transverse-interp`, etc.) & `siliconcordat/*`
   - For each repo found locally (and estimated cleanly for remote-only repos), compute BOTH:
     - **(A) Raw source/doc token estimate** (`bytes / 4`)
     - **(B) Dense Exact-Operator IR token estimate** (extracting ONLY theorem declarations, Lean signatures, mathematical formulas, Law-5 obstructions, counterexamples, & verified quantitative results — stripping boilerplate, tests, JSON logs, build artifacts!).
   - Also check `isPrivate` per repo so private competition repos (`wc-opti`, `wc-spec`, `halo-private`) stay strictly segregated from any non-ZDR endpoint!
2. **Exact Context-Window & Dollar Cost Matrix (`api.meta.ai/v1` vs Subscriptions vs Credits):**
   - Inspect `$HOME/Projects/expedition/scratch/META_CAPABILITY_PROBE.md` (and `api.meta.ai/v1/models` metadata if needed — `GET` only, `$0.00`, NEVER print `meta.txt`!) for exact context limits & pricing of `muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.0` (standard vs `/v1/batches` discount + prompt caching if documented). Note clearly that `llama-4-scout` (10M) was `404` on `meta.txt`!
   - Compare exact $/run and runs-per-$20-budget across:
     1. **Raw full-repo dump** (almost certainly wasteful / overflows!)
     2. **Dense Exact-Operator IR (`Stage A/B` stripped)** in 1 single mega-context pass (standard vs `/v1/batches` 50% off vs prompt caching)
     3. **Hierarchical / Pairwise-Atlas-Plus-Zoom** using **flat-rate subscriptions (`$0` extra credit!)** — `Muse` CLI, `Hermes` (`tencent/hy4`), `Qwen`, `Gemini`!
3. **Novelty & Value Gate (Honest Law 2/4 Assessment):**
   - Identify **3 concrete cross-repo bridges** (e.g., `bayt-al-hikma` classical geometric/algebraic invariants ⊗ `spliceware`/`continuum`/`cave-expedition` ⊗ `SiliStack`/`BW_16^int`/`D^*` ⊗ `siliconcordat`/`abios` `SYM-2P` ⊗ `Pure-Init` Lean 4.36.0) that a fragmented 100K-token lookup genuinely misses, AND state honestly when a Dense Exact-Operator IR fits inside `<=1M` tokens (so we get the full global-picture benefit at **10x–30x lower cost**!).
4. **Verify & Deliver:**
   - Write full cost & feasibility report to `$HOME/Projects/expedition/scratch/CROSS_REPO_WEAVER_COST_ANALYSIS.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/CROSS_REPO_WEAVER_COST_ANALYSIS.md" --safety-scan --include-host-hygiene` (`0` findings, `0` secrets, `0` host paths!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: repo count found, Raw vs Dense-IR total tokens, exact context limits & $/run across Meta `muse-*` (std vs `/v1/batches`) vs flat-rate subs, clear GO / COMPRESS-FIRST / NO-GO recommendation, `audit-check 0`, and SHA-256 of `CROSS_REPO_WEAVER_COST_ANALYSIS.md`. End final turn with `post_message` + `swarm_wait`.
