# Brief: `showcase-v2` — Refresh `Foundation-0/wc-showcase` (`isPrivate=true`) with All Round-03 Big Runs & Blinded Breakthroughs

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<300K`.

## Strict `H4` Boundary (MANDATORY!)
- **Gemini (YOU)** owns ALL data extraction, metric aggregation, verification scripts (`scripts/sync_metrics.py`, `data/metrics.json`, `3x -I` checks, `audit-check`), and git/GitHub ops.
- **`claude-opus-5-5` (`claude -p --model claude-opus-5-5 --effort high`)** is invoked **STRICTLY AND EXCLUSIVELY for pure static frontend UI/UX/CSS/SVG/JS visualization** (`index.html`, `style.css`, `app.js`, `charts.js`, `matrices.js`), reading ONLY the sanitized `data/metrics.json` & existing frontend files inside `$HOME/Projects/wc-showcase/`! ZERO ML/RL/quant/interp/HALO code or repos may EVER be passed to Claude!

## Mission
Upgrade `$HOME/Projects/wc-showcase` (`main@192e9f7`, `isPrivate=true`) so judges (at cutoff) and teammates (right now) see the full Round-03 synthesis live:
1. **Update `scripts/sync_metrics.py` → `data/metrics.json` (Gemini-only, `3x -I` bit-identical):**
   - Read-only harvest from verified disk artifacts (ZERO repo mutations outside `wc-showcase`!):
     - **`wc-opti` Round 03 (`@76fdabce26e2`, Blinded R2 PASS `0|0|3`, `72/72` mutate):** `3,443.67 tok/s` (`2.4836x` vs NVFP4 / `1.2637x` vs BF16, `3.0563x` 2-pt NVFP4 geomean), `-32.07 GiB` (`8192x1`) / `-57.72 GiB` (`68.27 GiB` `<80G`) / `-79.70 GiB` Tier-0 (`46.30 GiB`) at `16384x1`, `-52.82%` J/step (`4.989 tok/J`), `K=1152` `11.930x`, 24L steady `57.222x`, `Qwen3-4B P3` `1.560x`, `16/16 *-cpu16` `100%` SHA-256 exact (`5.6567x` 16T Rayon), `33/33` Lean 4.36.0 (`$3.19`).
     - **`wc-spec` Round 03 (`@dfaac9edc93d`, `61/61` mutate, `153/153` zero-escape):** `google/gemma-4-31B-it` jumps `7 -> 40/120` `pass@1` (`33.3%`, SFT diag `42/120`), `15 -> 44/120` `pass@4` (`36.7%`, `p=1e-5`), **`20 -> 53/120` `Riccati K=2` multi-turn REPL (`44.2%`, `p=3e-6`, exceeding `DeepSeek-V4.1-Flash` 1-turn `50/120` — qualify honestly as 2-turn REPL vs 1-turn!)**, union `55/120` (`45.8%`), `T3=24/30 (80%)`, `T4=12/30 (40%)`, `GaugeWhitenedActGRA` (`qr=7.72e-8`, `act_red=99.89%`, `54.0 GiB` free), live `G6 HALT_GOODHART` save at step 3, `$5.32`, `8,459` base + `704` live-verified teacher/repair corpus (`$3.53` Nebius).
     - **`transverse-interp` `14B-31B` Scale-Up (`@e8dc896e54bd`, Blinded R2 PASS `0|0|8`):** `W_white` `90.85%` mean cross-family closure (`Qwen3-14B kappa_64=87,197` <-> `Gemma-4-26B/31B ~50`), honest `FALSIFIED_AT_SCALE` natural ablation on `0`-KV-sharing `26B/31B`, `Had.16.3` `3/3` covariance spectral drift wins (`-14%/-35%/-31%`), BF16 `H4/H16/Had163 = 0.0` vs `H8_norm = 6.04e-4` (`$1.33`).
     - **Verified Exact-Math Breakthroughs (`250` brand-new Pure-`Init` Lean 4.36.0 theorems, `0` `Classical.choice`/`sorryAx`):**
       - `BW_16^int = 2 D_16 + RM(1,4)` <-> `H_16` (`58/58` Lean, Blinded R3 PASS `0|0|0`),
       - `(1/2) H_4 (x) Had.16.3` 64D lift (`102/102` Lean, Blinded R2 PASS `0|0|2`, **`98.085%`** outlier SQNR closure, `-9.525%` drift, `+3.679 dB` / `-65.37%` Walsh-aligned!),
       - Clean-room `0M+8S` Jacobi quartic doubling + Weber-8 + Vieta (`90/90` Lean), plus `2602.12266v3` exact ceiling (`-100.263391 < 104`).
   - Keep `NO_FORCED_BRIDGE` boundaries explicit, ZERO internal IDs if unneeded, ZERO secrets/host paths!
2. **Pure UI/UX Polish (`claude-opus-5-5 --effort high`, inside `$HOME/Projects/wc-showcase/` ONLY):**
   - Pass ONLY the updated `data/metrics.json` & existing static frontend files (`index.html`, `style.css`, `app.js`, `charts.js`, `matrices.js`) to `claude -p --model claude-opus-5-5 --effort high` to add crisp interactive Round-03 waterfall/tier/scale-ladder/BW16-lift SVG visualizations, updated Judge <-> Team toggle narrative, honest `K=2` vs `1-turn` footnotes, and updated Trace SHA drawer (`0` build tools, `0` external CDN dependencies!).
3. **Verify, Push & Signpost:**
   - Run headless Chromium CDP verification (`0` console errors, `0` page errors, all SVGs rendered, Judge/Team toggle works).
   - Run `3x -I` bit-identical check on `scripts/sync_metrics.py` + `audit-check $HOME/Projects/wc-showcase --safety-scan --include-host-hygiene` (`0` findings, `0` leaks).
   - Verify `gh repo view Foundation-0/wc-showcase --json isPrivate` (`true`), push to `main` (standalone `git -C ... push`), and post ONE crisp 5-line update on `Foundation-0/wc-opti#1` & `Foundation-0/wc-spec#1`.
4. **Receipt & Handoff:** Write `$HOME/Projects/expedition/scratch/WC_SHOWCASE_V2_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA + CDP check + receipt SHA-256) AND `swarm_wait(since=5938)` in the same turn.
