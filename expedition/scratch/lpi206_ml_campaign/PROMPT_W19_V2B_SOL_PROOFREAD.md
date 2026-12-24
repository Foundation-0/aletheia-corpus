# Task: W19-V2B — Fast Proofread, Strict `apros` Gate & PDF Rebuild of Paper 2 v2 (`codex/gpt-6.2-sol`)

URGENT SPEED PASS: We are replacing the live AlphaXiv version of Paper 2 (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`) immediately because v1 shipped with em dashes and lacked the unified post-Paper-2 resolution. Work FAST, surgically, and thoroughly in a single clean pass.

## 1. Files to Audit & Fix In-Place
Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/`
- `paper.md`
- `paper.tex`
- `references.bib`
- `generate_figures.py` + `figures/*.svg`
- `build_pdf.py` + `paper_print.html` + `paper.pdf` + `cover.jpg`

Reference rules & ground truth (read briefly to verify):
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (especially **Hard punctuation and pre-publish gates**: ZERO em dashes, ZERO spaced en dashes, ZERO spaced `--`, ZERO stock AI clichés, genuine direct voice matching Raz's style).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_LIVE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18BRIDGE1_MATH_ML.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_TRAIN1_SPEEDRUN.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_QUANT_PR.md`

## 2. Exact Proofread Checklist (Fix Every Defect Immediately!)
1. **Run the upgraded fail-closed mechanical `apros` + `clean-writing` v1.9.2 gate FIRST (`--dupes` enabled!):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
     "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.md" \
     "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.tex" \
     "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.pdf" \
     "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/figures/"*.svg
   ```
   Fix EVERY single flagged line cleanly (A1 em dashes, A2/A3 spaced dashes, A4 `clean-writing` v1.9.2 tell phrases / banned openers / frame openers, A5 internal IDs/host paths, A6 @-mentions, A7 `--dupes` duplicates, and tighten any bloated A8 paragraphs where helpful!) while preserving Raz's voice from the updated `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`!
2. **Prose elegance & narrative arc (`apros` voice check):**
   - Ensure the post-Paper-2 work (RMSNorm as a rank-1 Woodbury–Tikhonov resolvent, $\varepsilon \to 0$ radial annihilation vs non-cancelling Softmax–Hellinger curvature $1/4$, two exact obstructions, live `Qwen2.5-1.5B` Base & Instruct `TANG_KRON` breakthrough `0.116443` / `0.118210` KL and `140/142` & `141/142` exact FP32 arithmetic at 2 bits with zero custom loader, and `modded-nanogpt` transfer) flows seamlessly as the **wrapped-up resolution and conclusion** of Paper 2 — NOT a disconnected bolt-on!
   - Cut any stock AI intros, repetitive recaps, or stiff transitions while preserving Raz's dense causal reasoning, explicit uncertainty markers, and British/international consistency.
   - Ensure the Abstract and Conclusion are razor-sharp and completely up to date (including the exact unified conclusion!).
3. **Mathematical & empirical number audit (spot-check every key claim against the receipts):**
   - Exact RMSNorm Jacobian formula $J_x = \rho^{-1}(I_d + xx^\top/(d\varepsilon))^{-1}$ and $\varepsilon \to 0$ radial suppression $(\varepsilon/\rho^2)^2 \approx 3.01 \times 10^{-16}$.
   - Softmax Fisher $F_p = \operatorname{diag}(u)(I_V - uu^\top)\operatorname{diag}(u)$, inertia $(V-1, 0, 1)$, Hellinger curvature $1/4$.
   - Exact `345` zero-float rational checks (`Moissanite-Labs/quant#207`, commit `698cb122a840`).
   - Exact live `Qwen2.5-1.5B` numbers: H1 radial/tangential KL ratio `9.22e-15` (Base) and `-1.85e-14` (Instruct); H2 radial energy fraction `0.0025` (Base) and `0.0022` (Instruct), RTN KL `0.617648` / `0.636181`; H3 `RAW` `0.126903`/`0.139366` (`135`/`139`), `ACT_DIAG` `0.123329`/`0.125367` (`138`/`140`), `KRON_SIGMA` `0.128243`/`0.130359` (`138`/`140`), `TANG_KRON` **`0.116443`** (`-5.58%` vs `ACT_DIAG`, `5.30×` vs RTN, **`140/142`**) and **`0.118210`** (`-5.71%` vs `ACT_DIAG`, `5.38×` vs RTN, **`141/142`**), 3 `SHUFFLED_SIGMA` nulls (`B: 0.122603, 0.148661, 0.122522`; `I: 0.136302, 0.148863, 0.132601`).
   - Exact `modded-nanogpt` (`Moissanite-Labs/train#6`, `4ea6b93`) transfer & honest obstructions (ANVIL gradient Gram, degree-6 polynomial limit, softcap/MUDD, single-tensor CPU exact scope — no GPU speedup or packed-memory claim).
   - Ensure `paper.md` and `paper.tex` stay synchronized!
4. **Rebuild PDF + Cover & Re-Verify Fail-Closed Gates:**
   - If you edited `generate_figures.py` or `paper.md`, regenerate SVGs (`3×` multi-flag byte-identical check) and rebuild `paper.pdf` + `cover.jpg` cleanly via `build_pdf.py` (never write to `/tmp`!).
   - Verify **ZERO raw LaTeX leaks** (`\frac`, `\operatorname`, `\sum`, `$$`) and **ZERO KaTeX errors** in `paper.pdf`.
   - Re-run `verify_apros_gate.py` (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) on `paper.md`, `paper.tex`, `paper.pdf`, `paper_print.html`, and `figures/*.svg` — MUST EXIT `0` (`PASS`, `0` em dashes, `0` spaced en dashes, `0` spaced `--`, `0` AI clichés, `0` internal IDs, `0` `/home/` paths)!
5. **Also write a clean 1-paragraph AlphaXiv-ready `ALPHAXIV_V2_META.json`** inside `interp_headline_paper_v2/` containing exact `title`, `abstract` (verified `0` em dashes by `verify_apros_gate.py`!), and `authors: ["Ahraz Arifuddin"]`, so we can call `alphaxiv:publish_paper` immediately with ZERO manual copy-paste delay!

## 3. Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19V2B_SOL_PROOFREAD.md` with: fixes applied, final page count, SHA-256 of `paper.pdf` and `cover.jpg`, `verify_apros_gate.py` exact PASS summary across `.md`/`.tex`/`.html`/`.svg`/`.pdf` + `ALPHAXIV_V2_META.json`, and raw-TeX leak check (`0`).
