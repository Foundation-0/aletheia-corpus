# W18-TRAIN1 — NanoGPT Speedrun (`modded-nanogpt` + `Prime Intellect` + `Epoch`) × Moissanite-Labs `train` Operator Map & PR (`opencode/subq-savant-1.4-free`)

## Context (`LPI-215` + `LPI-221` + User Requests #70, #71, #79)
Raz shared three closely linked transformer training/architecture portals:
1. Local checkout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/modded_nanogpt_repo/` (and prior log `w13b_modded_nanogpt_savant.log`)
2. `https://www.primeintellect.ai/research/nanogpt-speedrun` (excavate live public page — ZERO CAPTCHA bypass; if unavailable, record cleanly and rely on `modded_nanogpt_repo` + verified sources!)
3. `https://epoch.ai/data/nanogpt-speedrun-record-time?view=graph`
And Raz explicitly confirmed that transformer training/architecture/speedrun optimizations belong in **`Moissanite-Labs/train`** (NOT `interp`!).

## Mission (4M-Context Deep Synthesis + Exact-Operator Verification + Clean `Moissanite-Labs/train` PR)
1. **Read Primary Sources:**
   - Inspect `modded_nanogpt_repo/train_gpt.py`, `train_gpt_medium.py`, `records/` (record progression history!), and `w13b_modded_nanogpt_savant.log`.
   - Fetch public text from `https://www.primeintellect.ai/research/nanogpt-speedrun` (and `epoch.ai` if publicly fetchable without any CAPTCHA/anti-bot gate).
   - Inspect `Moissanite-Labs/train` (`origin/main` + open PRs) and cross-reference our verified `Moissanite-Labs` operators (`interp_headline_paper/paper.md` Value-Brake vs Gate-Switch & RMSNorm-Fisher geometry; `quant` PC-WSC Hessian / Woodbury–Tikhonov spectral filtering; `loop` / `FERN-Looped-LM`; `muat` emergent representations).
2. **Strict Law-5 (`Stage A → B`) + `SOP-27` (`T1–T4`) Analysis:**
   - Decompose the `modded-nanogpt` + Prime Intellect speedrun gains into **bare mathematical operators** (orthogonalized updates / Muon / Polar Express Newton-Schulz, Value-Residual / U-Net skip connections, `ReLU²` vs `SwiGLU`, logit softcapping / RMSNorm radial geometry, zero-init residual projections, decoupled embedding/head scaling, FP8 matmul dynamics).
   - Identify **exact operator matches & honest obstructions** between these speedrun primitives and our verified Moissanite-Labs findings (e.g., HOW Value-Residual skips in `modded-nanogpt` mathematically interact with the L24–27 Value-Brake / Gate-Switch circuit we just published! HOW Polar Express / Muon polynomial orthogonalization relates to our exact-$\mathbb{Q}$ / Newton-Schulz / Woodbury–Tikhonov spectral conditioning! Which speedrun tricks HURT vs HELP downstream low-bit quantization!).
   - Run a concrete, self-contained **CPU verification script** (`verify_speedrun_operators.py`, `0` bare `assert`s, `3× R4` `-I -B`, `-I -O -B`, `-I -B -W error` using stdlib or `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) verifying exact numerical/algebraic properties of the mapped operators (e.g., Muon/Polar-Express singular-value contraction curves, Value-Residual affine readout Jacobian vs Value-Brake Theorem 1, `ReLU²` vs `SwiGLU` activation heavy-tail / clipping-threshold comparison!).
   - Propose **3 concrete, falsifiable Stage-1 experiments** tailored to `Moissanite-Labs/train` (exact hypothesis, baseline vs intervention, matched token/compute budget, exact kill gate).
3. **Package & Open Clean PR on `Moissanite-Labs/train` (`SOP-11b` + `apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`).
   - Checkout fresh `Moissanite-Labs/train` (`origin/main`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18_train1` (NEVER `/tmp`!). Create branch `research/nanogpt-speedrun-operator-map` (do NOT touch root `README.md` — `W18-R4` PR `#5` owns root `README.md`!).
   - Add `research/nanogpt-speedrun-operator-map/{README.md,verify_speedrun_operators.py}` (ZERO internal IDs `W18-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`, ZERO `/home/` paths, ZERO secrets, `WEIGHTS=0`, ZERO bare `assert`s; include clickable citation to our live AlphaXiv paper `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25` and `Moissanite-Labs/{train,quant,interp}`!).
   - Verify `verify_speedrun_operators.py` passes `3× R4` byte-identically (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`, push, and open a clean PR on **`Moissanite-Labs/train`** (`gh pr create`).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_TRAIN1_SPEEDRUN.md` in strictly **`<= 18 lines`**: PR URL, commit SHA, Prime Intellect / modded-nanogpt portals covered, key exact-operator matches & obstructions, `3× R4` verification pass summary, top 3 falsifiable `train` Stage-1 experiments, and hygiene status (`0` issues).
