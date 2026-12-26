# W20-PAPER3-TITLE-ABSTRACT-POLISH: Restore Catchy Title & Full "Why Read This" Abstract (Preserving 100% of Astra's Technical Audit)

You are performing a targeted **Title, `TITLE_OPTIONS.md`, and Abstract upgrade** on **Paper 3** staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/`

## 0. Context & Strict Preservation Rule
The technical audit (Codex 6.3 Astra) and typo proofread (DeepSeek v4.1 Flash) verified EVERY number, equation, conditional caveat, citation, table, and SVG inside the body of `paper.md`. **DO NOT weaken, alter, or overwrite ANY verified body theorems, numbers, tables, citations, or SVGs.**

However, during technical tightening, the title and abstract were over-compressed into a 5-sentence lab stub (`"Synchronous Control for Iterative Denoising: Token Churn, Transport and Memory Costs"` + 390-character abstract) that hides 80% of the paper's actual scope (the four fluid relaminarisation operators, the honeycomb/RMSNorm duality, the 435-pair ordering audit, the conditional hardware energy / 128x SRAM cliff / `K* = 3/2` external codec crossover, the Stage-1 `447x-780x` bare-metal C++20 engine, and the `420` + `537,983` exact checks) and uses unexplained jargon (`N1-2`, `N2-2`) in the abstract.

## 1. Read First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md` (focus on Title, Abstract, Section 1, Section 8, Conclusion so the abstract matches EVERY body claim with 100% precision!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER3_ASTRA_REVIEW.md` (to honor EVERY single conditional qualifier Astra verified!)

## 2. Exact Targeted Upgrades
1. **Lead Title (in `paper.md`, `ALPHAXIV_PAPER3_META.json`, and Option 1 of `TITLE_OPTIONS.md`):**
   Use a catchy, punchy, technically faithful lead title:
   `Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion`
   (or an equally crisp variant with ZERO em dashes and consistent British spelling!).
2. **`TITLE_OPTIONS.md` (6 Distinct Options Spanning Catchy + Tight Academic Styles):**
   Include 6 genuinely distinct candidates with 1-sentence rationales so the author can choose directly:
   - Option 1 (lead): `Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion`
   - Option 2 (fluid + geometry hook): `Relaminarising Diffusion: The Four Operators Missing from Standard Denoising Loops`
   - Option 3 (hardware / silicon hook): `The Silicon Mirror: Memory Cliffs, External Codecs and Bare-Metal Diffusion`
   - Option 4 (control / dLLM hook): `Commit Without Chatter: Synchronous Scan-Cycle Control for Iterative Diffusion`
   - Option 5 (strict empirical style): `Synchronous Control for Iterative Denoising: Token Churn, Transport and Memory Costs`
   - Option 6 (short punchy handle): `Scan, Relaminarise, Commit`
3. **Full, Crystal-Clear "Why Read This" Abstract (~180 to 230 words, matching `paper.md` and `ALPHAXIV_PAPER3_META.json` VERBATIM):**
   - **Opening 2 sentences (the hook & problem):** Plainly explain why readers working on diffusion language models, flow matching, control, or bare-metal inference should read this paper: iterative denoising loops today run without formal scan-cycle semantics, apply only one of four fluid relaminarisation operators, and ignore hardware memory hierarchies.
   - **Core unified contributions (100% faithful to Astra's verified caveats!):**
     - Six-stage synchronous scan-cycle architecture (`read all, compute, relaminarise, project, latch or reset, commit all`), exact bounds on deadband hysteresis, cyclic interlock priority arbitration, simultaneous KKT projection, shared-map verifier blindness, and a `435`-pair operator-ordering audit (`210` order-sensitive witnesses, `225` agreements on tested inputs) locking hard latches strictly to inference.
     - Four-operator relaminarisation decomposition (scale-selective hyperviscosity, Reynolds-Orr bypass damping, exact Helmholtz-Hodge curl removal, and a honeycomb transverse damper dual to the finite-epsilon RMSNorm radial blind spot from our companion Transformer paper — NO raw BibTeX keys like `[paper2radial]` in the abstract!).
     - Conditional hardware cost model separating quadratic transport action from linear memory costs (`128x` L1-to-HBM spill penalty and `K* = 3/2` external language codec crossover under stated costs and codec floor) paired with a bare-metal C++20 Stage-1 engine (`100/100` gates, `66/66` mutants, bit-exact Python parity, `447x` to `780x` parallel speedups across CPU runs).
     - Five-seed bare-metal C++20 Stage-2 neural tests trained from scratch in `12.13` seconds (`6 of 7` preregistered gates pass): modular decoding cuts held-out constraint violations by `51.80%` vs irreversible decoding (`63.39%` vs matched random reset) while failing the single committed-token churn gate (`15,775` vs `3,009` flips), and continuous ring transport passes all three endpoint gates (`29.84%` lower 8-step MSE) while equal-arc turning (`0.003124` to `0.012242`) and raw midpoint skew rise even as the normalised skew fraction falls (`0.038047` to `0.028857`).
     - Backed by `420` exact-rational operator checks plus `537,983` exact replay checks in public code, with synthetic-task scope and unmeasured real-model transfers stated explicitly.
   - ZERO raw BibTeX keys (`[paper2radial]`), ZERO unexplained internal codes (`N1-2`/`N2-2` explained plainly!), ZERO em dashes, consistent British spelling (`relaminarisation`, `normalised`, `minimising`, `generalisation`, `behaviour`).

## 3. Rebuild & Verify Fail-Closed Gates
1. Update `paper.md` (Title & Abstract ONLY — keep body untouched!), `ALPHAXIV_PAPER3_META.json`, and `TITLE_OPTIONS.md`.
2. Rebuild `paper.tex` (`md_to_tex.py`) and `paper_print.html` + `paper.pdf` + `cover.jpg` (`build_pdf.py`) inside `paper3_diffusion_dssc/`.
3. Run fail-closed `verify_apros_gate.py --dupes` across ALL 10 staged files (`paper.md`, `paper.tex`, `paper_print.html`, `paper.pdf`, `ALPHAXIV_PAPER3_META.json`, `TITLE_OPTIONS.md`, `figures/*.svg`) — MUST exit `0`!
4. Run PyMuPDF (`fitz`) check confirming `0` em dashes (`\u2014`), `0` internal IDs, `0` `/home/` paths, `0` KaTeX/LaTeX errors, non-empty pages, and matching lead title on Page 1.

## 4. HARD STOP — DO NOT PUBLISH!
Write a concise `<=14 lines` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER3_FINAL_POLISH.md`
Include final lead title, updated SHA-256 of `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_PAPER3_META.json`, PDF page count, PyMuPDF em-dash count (`0`), and `verify_apros_gate.py --dupes` exit code (`0`).
