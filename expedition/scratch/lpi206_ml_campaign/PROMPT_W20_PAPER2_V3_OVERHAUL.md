# W20-PAPER2-V3-DRAFT: Complete Overhaul of Paper 2 (v3) for PI Review

You are executing a complete editorial and structural overhaul of Paper 2 to produce **v3**, staged cleanly in a NEW directory for mandatory author review BEFORE any publication to AlphaXiv or GitHub Pages.

## 0. Mandatory Style & Input Files to Read First
Read these files completely BEFORE writing a single word of Paper 2 v3:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/ALPHAXIV_V2_META.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/references.bib`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/build_pdf.py`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/md_to_tex.py`
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/generate_figures.py`

If you search for supporting verified data in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`, ALWAYS bound searches (`rg --max-filesize 2M -g '*.md' -g '*.json'`). NEVER alter or mutate any file in `interp_headline_paper_v2/`.

## 1. Staging Directory
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/` and copy `vendor/`, `cover.jpg`, `references.bib`, `figures/`, `generate_figures.py`, `build_pdf.py`, and `md_to_tex.py` from `interp_headline_paper_v2/` so v3 builds completely independently.

## 2. Author Editorial Mandate (EVERY Item Is Mandatory)

### Requirement A: Catchy, Model-Agnostic Title (NO "Qwen" in the Title!)
- The v2 title (`"When a Value Brake Fails to Predict Bit Allocation in Qwen2.5"`) is rejected: it leads with a specific checkpoint name (`Qwen2.5`) and reads like a narrow negative-result note instead of a foundational Transformer geometry paper.
- Write a **catchy, memorable, model-agnostic title** grounded strictly in the paper's verified discoveries AND connected naturally to active Transformer research themes (**Transformers, NanoGPT, pretraining, mechanistic interpretability, Plato's Key / radial annihilation / RMSNorm readout geometry / Value-Brake / bit allocation**).
- ZERO occurrence of `Qwen` or `Qwen2.5` anywhere in the title (keep `Qwen2.5-1.5B` strictly in the experimental setup, tables, and data captions where it is the measured checkpoint).
- Produce `TITLE_OPTIONS.md` in `interp_headline_paper_v3/` listing **5 genuinely distinct, sharp title candidates**:
  - Option 1 (Lead title compiled into `paper.md`, `paper.tex`, `paper.pdf`, `paper_print.html`, and `ALPHAXIV_V3_META.json`)
  - Options 2 through 5 (distinct angles: e.g., mechanistic interpretability & Plato's Key angle; Transformer & NanoGPT pretraining/readout angle; low-bit quantisation & tangential geometry angle; punchy short title).
  - Include a crisp 1-sentence rationale under each option.

### Requirement B: Crystal-Clear, Up-to-Date Abstract ("What Is This About / What Does It Solve / Why Should I Read It?")
- Rewrite the abstract from scratch so a reader understands in the **first two sentences**:
  1. What problem this paper exposes and solves (why mechanistic interpretability interventions such as steering and circuit patching mislead Transformer bit allocation, quantisation, and readout diagnostics).
  2. Why it happens geometrically (in RMSNorm Transformers, the final normalisation Jacobian is an exact rank-1 Woodbury-Tikhonov resolvent whose radial direction collapses by $O(\epsilon^2)$, leaving a blind radial channel while the softmax Fisher preserves exact Hellinger curvature $1/4$ strictly on the tangential subspace).
  3. What concrete operator replaces broken heuristics (`TANG_KRON`, coupling full within-block activation second moments with Fisher-RMSNorm row weights, cutting 2-bit final down-projection KL by `5.30x` to `5.38x` over round-to-nearest and `5.58%` to `5.71%` over diagonal activation proxies while recovering FP32 arithmetic totals `140/142` and `141/142` with zero custom loader overhead).
  4. Why readers working on **Transformers, NanoGPT / pretraining, mechanistic interpretability (including Platonic representation / Plato's Key probes), and low-bit quantisation** should read this paper now, including exact architectural transfer to `modded-nanogpt` and the full scope/honesty caveats (`345` exact rational checks, single-tensor CPU clipping scope, `766` held-out prose positions, `142` arithmetic prompts).

### Requirement C: Explicit "Why Is This Useful / Concrete Unlocks / Estimated Scenario Gains" Upgrade
- Sharpen **Section 1 (Introduction)** so Page 1 immediately hooks the reader on:
  - The practical conflict between interpretability-guided engineering and real Transformer readout geometry.
  - How radial annihilation at RMSNorm connects mechanistic interpretability (steering, fingerprinting, Platonic manifold / Plato's Key cross-model invariants), pretraining dynamics (`modded-nanogpt` readout intervals and weight decay), and 2-bit/3-bit quantisation (`TANG_KRON`).
  - A crisp bulleted **"What This Paper Gives You"** roadmap right in Section 1.
- Add a dedicated, substantive section **"Practical Utility, Concrete Unlocks, and Estimated Scenario Gains"** (placed cleanly right after Architectural Transfer and before Scope, Limitations and Open Problems, renumbering sections cleanly) that explicitly answers:
  1. **How and why this is useful across four real workflows:**
     - **Workflow 1: Consumer & Edge Low-Bit Quantisation (8 GB GPUs like RTX 3080, Unified-Memory Apple Silicon):** Why circuit-importance heuristics fail, how `TANG_KRON` reduces 2-bit KL by `5.30x-5.38x` with zero custom inference loader, and how to avoid the two proved obstructions (diagonal-input sign reversals and MSE-vs-KL inversions).
     - **Workflow 2: Mechanistic Interpretability, Steering & Plato's Key / Cross-Model Fingerprinting:** Why raw residual-stream norm or linear decodability creates radial-direction illusions before RMSNorm, how projecting onto the tangential Fisher-RMSNorm subspace separates true logit drivers from blind radial components, and what this unlocks for cross-checkpoint and Platonic-representation comparisons.
     - **Workflow 3: Pretraining & NanoGPT Speedruns (`modded-nanogpt`):** How the fixed-readout winner-interval theorem and exact Woodbury-Tikhonov Jacobian explain why final-layer readout dynamics behave differently from interior blocks, giving concrete diagnostic levers for logit capping, RMSNorm epsilon choices, final-layer weight decay, and late-stage pretraining stability.
     - **Workflow 4: Architecture & Quantisation Audit Protocol:** A concise 4-step practitioner checklist directly derived from the theorems so teams stop tuning diagonal or weight-MSE proxies that invert true KL risk.
  2. **A Dedicated Scenario Gains Table — STRICTLY Separating Verified Measurements from Modeled Projections (Zero Bluffing!):**
     - Column 1: Scenario / Workflow
     - Column 2: Concrete Mechanism / Unlock from This Paper
     - Column 3: **Verified Measured Gains (This Paper)** — ONLY exact verified figures already proven in v2 (e.g., `5.30x` / `5.38x` 2-bit KL reduction vs RTN; `5.58%` / `5.71%` vs `ACT_DIAG`; `140/142` & `141/142` FP32 arithmetic recovery with `0` custom loader overhead; `~10^-14` radial-to-tangential KL floor vs `~10^-16` predicted; `33/27` restored swaps on Value Brake; `345` exact rational checks).
     - Column 4: **Estimated Scenario Gains (Modeled, Explicit Assumptions)** — explicitly tagged `[Modeled estimate]` with transparent arithmetic/assumptions (e.g., projected VRAM savings moving dense projections from FP16/4-bit toward 2-3 bit on 8 GB VRAM / 32-64 GB unified memory if the single-tensor `TANG_KRON` gains generalize across full model blocks; avoided bit-budget misallocation vs naive circuit protection; faster false-positive pruning in interpretability patching sweeps; tighter diagnostic filtering in NanoGPT pretraining ablations), PLUS the exact verification test required to promote each modeled estimate to a measured claim.
- Upgrade **Conclusion** so it closes clearly on practical unlocks, verified theorems, and open empirical transfers.
- **Data Integrity Rule:** NEVER invent, alter, or round away ANY verified empirical number or theorem from v2. Every single number from v2 tables (`33`, `27`, `150`, `3.01e-16`, `3.83e-16`, `9.22e-15`, `-1.85e-14`, `0.116443`, `0.118210`, `5.58%`, `5.71%`, `5.30`, `5.38`, `140/142`, `141/142`, `766`, `345`, etc.) must stay 100% faithful.
- Check if `references.bib` needs clean citations added for `modded-nanogpt` (Keller Jordan et al.), Platonic Representation Hypothesis (Huh et al., 2024) / Platonic Manifold portal if cited in text — only cite real verified works already present in v2 or cleanly verified from our campaign docs (zero fabricated citations!).

### Requirement D: Strict `apros` + `clean-writing` v1.9.2 + Zero Em Dashes + Fail-Closed Verification
- Apply `apros` (`SKILL.md`, `clean-writing.md`, `source-examples.md`) faithfully:
  - Preserve Raz's voice, causal density, British spelling (`quantiser`, `minimising`, `normalisation`, `generalisation`, `behaviour`), and honest uncertainty.
  - Zero stock intros, zero AI filler clichés, zero hype.
  - **ZERO EM DASHES (`—`, U+2014, `---` in TeX, `&mdash;`, `\textemdash`)** anywhere in `paper.md`, `paper.tex`, `paper_print.html`, `paper.pdf`, `ALPHAXIV_V3_META.json`, `TITLE_OPTIONS.md`, or `figures/*.svg`! Check SVG titles/labels too!
  - **ZERO internal IDs** (`Track S*`, `EXP-*`, `LPI-*`, `W18`, `W19`, `W20`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`) and **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**.
- Rebuild ALL artifacts in `interp_headline_paper_v3/`:
  - `paper.md`
  - `paper.tex` (update `md_to_tex.py` if needed so no `---` em dashes or broken tables appear)
  - `paper_print.html` and `paper.pdf` (via `build_pdf.py` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or system python matching v2)
  - `ALPHAXIV_V3_META.json` (`title`, `abstract`, `authors: ["Ahraz Arifuddin"]`)
  - `TITLE_OPTIONS.md`
  - Check `figures/*.svg` and regenerate only if needed; ensure zero em dashes in SVGs.
- Run fail-closed `verify_apros_gate.py --dupes` across EVERY generated output:
  ```bash
  PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.md" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.tex" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper_print.html" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.pdf" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/TITLE_OPTIONS.md" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/figures/"*.svg
  ```
  Fix EVERY single finding until exit code is `0`!
- Also run a quick PyMuPDF (`fitz`) sanity check confirming `paper.pdf` page count, `0` `\u2014` characters, `0` `Qwen` in the title line, and non-empty text on every page.

## 3. HARD STOP — DO NOT PUBLISH!
- **DO NOT upload to AlphaXiv, DO NOT push to GitHub, and DO NOT touch `Moissanite-Labs/interp#37`.** This run strictly stages v3 locally for mandatory author review.

## 4. Deliverable Receipt
Write a concise receipt (`<=18 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER2_V3_DRAFT.md`
Include:
- Lead title (and confirm 0 "Qwen" in title) + path to `TITLE_OPTIONS.md`
- Exact paths + SHA-256 hashes for `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_V3_META.json`
- PDF page count, word count, PyMuPDF em-dash count (`0`), internal-ID grep count (`0`)
- Exact exit code (`0`) of `verify_apros_gate.py --dupes` across all staged files
- Short 3-line summary of the new abstract angle and Scenario Gains table.
