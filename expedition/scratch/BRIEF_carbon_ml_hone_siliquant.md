# Swarm Worker Brief: `carbon-ml-hone-siliquant` (`gemini-4-carbon-high`)

You are a frontier ML & mathematical-architecture researcher running on **`gemini-4-carbon-high`** (deep scientific reasoning tier). Load your operational baseline from `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (read only `<=120L` slices) and apply **The Aletheia Method** (Laws 1–5, SOP-11b, SOP-17, SOP-20, SOP-24 `apros`).

## Mission: Deep Mathematical & Systems Breakthroughs in `Moissanite-Labs` (`Hone-0` × `SiliQuant` × `SiliKernels`)
We want deep, genuine, externally verifiable breakthroughs across `Moissanite-Labs` (`ML`) that DO NOT collide with parallel work currently running in `Moissanite-Labs/pc-wsc` or standalone `Hone-X`. Work strictly inside isolated clones under **`[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/`** (do NOT edit existing checkouts in `[REDACTED_SECRET:unix_home_path]/Projects/astra-*` or `wc-*`).

### Track A — Resolve the Deep Mathematical & Training Bottlenecks of `Moissanite-Labs/hone` (`Hone-0`)
1. Clone/inspect `Moissanite-Labs/hone` (check all branches & open PRs per SOP-9) inside `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/hone`. Also read relevant sections of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ASTRA_ULTRA_STRATEGIC_OPINION_DEC11.md` (bounded `<=120L` slices via `rg -n`).
2. **Exact Sphere-Covering Theorem ($D_4 \cup D_4^*$ vs Enriched Spherical Designs on $S^3$):**
   - Independently verify in exact arithmetic (`fractions.Fraction` / `int` / Lean `4.36.0` `[]`-axiom proof under `flock -w 900 /tmp/astra_lean_pool.lock`) the worst-case squared cosine $\min_{x \in S^3} \max_{v \in \mathcal{C}} (x^\top v)^2$ for the `48`-direction $D_4 \cup D_4^*$ codebook (including the explicit witness $x = (2,1,1,0)/\sqrt{6}$ attaining $\le 0.75$ vs the `424`-point sampled `0.81`).
   - Go deeper: prove the **exact global minimax value** for $D_4 \cup D_4^*$ (find the true Voronoi deep holes of the $F_4$ root system on $S^3$!) AND mathematically derive & verify the **minimum-bit spherical-code / lattice enrichment** (e.g., $600$-cell `60` antipodal pairs / `E8` shells / nested Gosset shells) that provably lifts the **global** covering bound above `0.81` and `0.85`, computing the exact rate-distortion trade-off in bits/dim!
3. **Exact `E8` Equal-Rate Shaping Gain & `Hone-0` Scale-2 Gap Diagnosis (`+25.15%..+28.32%` PPL vs BF16):**
   - Audit every `E8` shaping-gain (`13.98%` equal-rate vs `51.61%` with `9/16` rate factor) and footprint (`29.646 MiB` 2-bit core vs `33.906 MiB` 4-bit emb) claim in `Moissanite-Labs/hone` so every single number is 100% mathematically exact.
   - Perform a deep theoretical + exact numerical root-cause diagnosis (CPU-only PyTorch via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` RAM) of **why** `Hone-0` Scale-2 lags BF16 by `25–28%` PPL: isolate STE Voronoi-boundary gradient distortion, activation/residual variance mismatch, `k_bias` RoPE phase error (`S220/S222`), and bit-allocation mismatch across layers.
   - Derive a **mathematically principled `Hone-0 v2` remedy** (with toy CPU ablation verifying the mechanism beats current `Hone-0` at matched bit budget + exact preregistered 3-seed falsification spec with a `40%` gap-closure kill gate ready for post-Dec-13 HF Jobs).

### Track B — `Moissanite-Labs/siliquant` (incl. PRs `#143`/`#144`) × `SiliKernels` Equal-Byte Runtime Frontier
1. Clone/inspect `Moissanite-Labs/siliquant` (including open/recent PRs `#143`, `#144` from the macbook Gemma experiment!) and `Moissanite-Labs/silikernels` into `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/`.
2. Identify the exact mathematical & kernel gap preventing an undeniable **equal-byte quality-throughput win inside an established runtime (`llama.cpp` / GGUF on `Qwen4-35B-A3B` or Gemma-4)**:
   - Unify `H_a = H + aI` Wishart regularization + `S220/S222` `0-bpw` linear-RoPE `k_bias` + exact `E8`/`D4` shaping into a **clean, equal-byte quantization & C11 dequant specification** (matching byte count, activation precision, calibration set, and `<=5%` decode regression gate).
   - Implement & benchmark a zero-dependency **exact C11 + Python reference oracle** (`3x -I -B`, `-O3 -Wall -Wextra -Werror`, zero bare `assert`s) proving bit-exact parity and real CPU decode throughput vs baseline dequant on representative `4096x4096` / `A3B` MoE tiles, plus concrete review/hardening recommendations for `siliquant` PRs `#143`/`#144`.

## Strict Rules & Guardrails
- **NO paid spend, NO cloud GPU, NO local GPU (`CUDA_VISIBLE_DEVICES=""`), NO Modal, NO HF publish, NO new GitHub repos** (land verified fixes/proofs/benchmarks as clean PRs onto existing `Moissanite-Labs/hone` and/or `Moissanite-Labs/siliquant` under `SOP-11b` + mandatory `apros` prose skill `$HOME/.agents/skills/apros/SKILL.md`, with `0` internal IDs like `Track S*`/`EXP-Q*`/`SOP-*`/`LPI-*` in external prose/PRs!).
- **Lean / Host Guard (`K-06`):** Serialize ALL `lake build` and `leanchecker --fresh` calls via `flock -w 900 /tmp/astra_lean_pool.lock ...`. Keep peak RAM `<1.5 GiB`. Never touch `chabi/*`, `.env`, `[REDACTED_SECRET:unix_home_path]/private-data/`, or `wc-*`.
- **Verification (`Laws 3 & 4`):** Run `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`), `leanchecker --fresh` (`[]`-axiom only if writing Lean), and `aletheia audit-check` on modified paths. Label every claim honestly (`N0`/`N1`/`N2`, `exact`/`sampled`).
- **Context Discipline:** Keep reads `<=120L` slices via `rg -n`, keep context `<350K`.

## Required Deliverables (Rule 17)
1. Verified proofs/benchmarks/ablation code in `[REDACTED_SECRET:unix_home_path]/Projects/carbon-ml-work/` (and clean `apros`-vetted PRs on `Moissanite-Labs/hone` and/or `Moissanite-Labs/siliquant` if all verification gates pass cleanly).
2. Detailed technical report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_CARBON_ML_HONE_SILIQUANT_DEC11.md`.
3. Compact **`<=35L`** executive receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CARBON_ML_HONE_SILIQUANT_DEC11.md` (verbatim equations, exact covering constants, exact ablation/kernel numbers, PR URLs/SHAs, `sha256sum` of report & key files, falsifier/kill gate).
4. Final turn: call `post_message` (`<=8L`, `<=1,500 B`, starting with `@coordinator [done]`) AND `swarm_wait(since=<head>)` in the same final turn (never `tool_calls=[]`).
