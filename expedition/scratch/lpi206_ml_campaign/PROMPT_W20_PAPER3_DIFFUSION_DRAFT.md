# W20-PAPER3-DIFFUSION-DRAFT: Complete Draft of Paper 3 (Diffusion, Scan-Cycle Control, Relaminarization & Bare-Metal C++20) for PI Review

You are drafting **Paper 3**, a standalone, publication-grade research paper consolidating all of our new diffusion, synchronous control, fluid relaminarization, loop-invariant, and bare-metal C++20 work since Paper 2. Stage everything cleanly in a NEW directory for technical review and mandatory author approval BEFORE any AlphaXiv upload or website integration.

## 0. Mandatory Style & Primary Source Files to Read First
Read these style guides completely BEFORE writing prose:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`

Read these primary verified research sources (NEVER invent or round away any verified measurement; ALWAYS bound any `rg` with `--max-filesize 2M -g '*.md'`):
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_DIFFUSION_LAB_BLUEPRINT.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_FLOW_PLC_DIFFUSION.md`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_RELAMINARIZATION_DIFFUSION.md`
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_HONE_VERGE_DIFFUSION_LOOPS.md`
10. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_SILICON_MIRROR_DIFFUSION.md`
11. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE1.md`
12. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md`
13. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md`
14. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_CREATE_DIFFUSION_REPO.md` (for exact public repo URL `https://github.com/Moissanite-Labs/diffusion` and reproduced Stage-1 parallel speedups)
15. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json` (so Paper 3 cites Paper 2 cleanly by its updated v3 title!)
16. Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/{build_pdf.py,md_to_tex.py,generate_figures.py}` to reuse the exact battle-tested PDF/LaTeX/SVG build pipeline and visual theme!

## 1. Staging Directory
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/` and copy `vendor/` plus adapted `build_pdf.py` and `md_to_tex.py` from `interp_headline_paper_v3/` so Paper 3 compiles cleanly into matching `paper.md`, `paper.tex`, `paper_print.html`, `paper.pdf`, `cover.jpg`, `references.bib`, `figures/*.svg`, `TITLE_OPTIONS.md`, and `ALPHAXIV_PAPER3_META.json`.

## 2. Author Editorial Mandate (Every Requirement Is Non-Negotiable)

### Requirement A: Catchy, Memorable Title + 5 Candidates (`TITLE_OPTIONS.md`)
- Craft a **catchy, punchy, model-agnostic title** grounded strictly in the paper's core synthesis: diffusion models as synchronous scan cycles, fluid relaminarization operators, and bare-metal hardware alignment (linking trending research threads: Diffusion LLMs, Flow Matching, Control Theory / PLC Scan Cycles, Fluid Relaminarization, and Bare-Metal C++ / Silicon-Aware Inference).
- Produce `TITLE_OPTIONS.md` with **5 genuinely distinct, sharp title options** (Option 1 = lead title compiled into all outputs; Options 2-5 covering distinct angles: control/scan-cycle, fluid relaminarization, bare-metal silicon mirror, and short punchy handle), each with a 1-sentence rationale.

### Requirement B: Crystal-Clear "Why Should I Read This?" Abstract
- Open in the first 2 sentences with **what problem this paper solves and why it matters**: current diffusion models run iterative denoising loops through Python stacks without formal scan-cycle control, without complete fluid relaminarization, and blind to hardware memory cliffs.
- Clearly state the unified architecture, exact verified theorems, empirical benchmarks, AND honest failure boundaries:
  1. **Synchronous Scan-Cycle Control (DSSC):** Modeling diffusion steps as synchronous PLC-style scan cycles (`Read-All -> Compute -> Relaminarize -> Project -> Latch/Reset -> Commit-All`), proving local anti-Zeno hysteresis (`Delta > 2*delta`) still livelocks on cyclic interlocks without priority-DAG arbitration, sequential barrier steps violate simultaneous KKT feasibility, and shared-map verifiers have zero diagnostic sensitivity (`J1 - J2 = 0`).
  2. **Four-Operator Fluid Relaminarization:** Standard denoising implements only 1 of 4 relaminarization operators; we prove exact algebraic roles for Reynolds-Orr bypass damping (fixing `13/2` non-normal transient growth where naive symmetrization diverges at `7/4`), exact Helmholtz-Hodge curl removal, a honeycomb transverse damper `I - beta (I - v_hat v_hat^T)` (exact orthogonal dual of the RMSNorm radial blind spot from Paper 2), and `p = 2` hyperviscosity (`86x` vs `6x` selectivity).
  3. **Operator-Ordering Law & Hardware Energy Mirror:** Auditing all `435` pairwise operator combinations exposes `210` non-commuting order witnesses and `225` agreements, locking the canonical pipeline order and smooth-proposals-only training boundary. Under a weighted Dirichlet energy `E(v) = sum w_e ||v_e||^2` unifying resistive Thomson networks, digital CMOS memory tiers (`Reg=1, L1=5, L2=20, HBM=640`), and Benamou-Brenier action, spilling L1 triggers a `128x` energy cliff and external language codecs strictly beat internal projections for every multi-step diffusion model (`K >= 2`, exact crossover `K* = 3/2`, subject to codec rate-distortion floor).
  4. **Exact Verification & Bare-Metal C++20 Results (Stage-1 & Stage-2 Neural + Honest Surprises):** Verified by `420` exact-rational operator checks plus `537,983` exact integer/rational surprise-peel checks across 3 R4 modes. Stage-1 bare-metal C++20 achieves `100/100` gates, `66/66` mutant detections, bit-exact `0` parity diff against Python, `89.58%` valve compute-skip, and `447x` to `780x` parallel speedups (`94x` to `181x` single-threaded). Stage-2 trains real 5-seed AVX-512 neural networks from scratch inside L2 cache (`1.19 MiB` / `1.21 MiB`) in `12.13s` total wall time: the discrete denoiser cuts held-out constraint violations by **51.80%** vs irreversible decoding (`47.00% -> 22.66%`) and **63.39%** vs matched random-reset (`40.94%` skip, `5/5` seeds), while the continuous velocity network cuts NFE=8 endpoint MSE by **29.84%** (`sliced W2: 0.0957 -> 0.0805` vs overdamped null `0.4694`). Critically, we also report and peel **two honest failures**: Stage-2 discrete churn rose (`15,775` vs `3,009` flips, partitioning into `5,916` repair / `4,068` neutral / `5,791` regress, failing the anti-chatter gate), and continuous discrete turning rose (`0.003124 -> 0.012242`) alongside raw midpoint skew even as normalized skew fraction fell (`0.038047 -> 0.028857`).

### Requirement C: Structure & Dedicated "Practical Utility, Concrete Unlocks, and Estimated Scenario Gains" Section
Organize Paper 3 with surgical clarity and narrative drive:
1. **Abstract** (sharp, plain, zero LaTeX noise in JSON metadata, crystal-clear "why read this")
2. **1. Introduction** — Hook immediately on why iterative diffusion sits at the intersection of industrial control loops, fluid relaminarization, and hardware memory hierarchies; include a crisp **"What This Paper Gives You"** summary list.
3. **2. Diffusion as a Synchronous Scan Cycle (DSSC)** — Synchronous snapshot/commit semantics, SR-latch anti-Zeno hysteresis (`Delta > 2*delta`), cyclic interlock livelock (`24/48 -> 6` switches via priority DAG), simultaneous KKT barrier projection & Farkas infeasibility, exact SNR normalization `s/sigma_t`, and independent cross-channel verification vs shared-map blindness (`J1 - J2 = 0`).
4. **3. Four-Operator Fluid Relaminarization and the RMSNorm Duality** — Complete algebraic decomposition: (i) standard scalar denoising / `p = 2` hyperviscosity (`86x` vs `6x` selectivity, collapse at `nu = 1`), (ii) Reynolds-Orr bypass damping (`13/2 -> 7/8` vs diverging naive symmetrization `7/4`), (iii) exact Helmholtz-Hodge curl projection, and (iv) honeycomb transverse damper `I - beta (I - v_hat v_hat^T)` as the exact orthogonal dual to the final-RMSNorm radial annihilator `I - x_hat x_hat^T` from Paper 2.
5. **4. Operator Ordering, Loop Invariants, and the 435-Pair Non-Commutativity Audit** — Summary of loop-invariant obstructions (Lyapunov `P`, expanding products of stable factors `AB > 1`, cache slot aliasing `1/2 -> 3/2`, floor-rounding 2-cycles), the `435`-pair audit (`210` unequal witnesses / `225` agreements), why valves must precede Helmholtz-Hodge and damping must precede KKT projection, and the **smooth-proposals-only training boundary** (hard latches strictly inside inference scan cycles).
6. **5. Silicon-Mirror Energy Geometry: SRAM Cliffs and the External Codec Crossover** — Unified energy `E(v) = sum w_e ||v_e||^2` across Thomson resistive networks, CMOS tiers (`Reg=1, L1=5, L2=20, HBM=640`), and Benamou-Brenier action (`+c^T W c > 0` curl waste); exact `128x` L1-to-HBM overflow cliff; exact external language codec crossover `K* = 3/2` (`K=1` AR internal wins; `K >= 2` diffusion external wins subject to rate-distortion floor `eps_codec`); switching activity (`alpha = 0` latched vs `alpha = 1` chattering).
7. **6. Bare-Metal C++20 Stage-1 Engine: Parity, Mutants, and Speedups** — Exact hardware/compiler specs (`i9-11900H`, `GCC 16.2.1`, `-std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror`, zero external ML libs), `100/100` gates, `66/66` mutant kills, bit-exact `0` parity diff across Suites A/B1/B2, L1/L2 cache footprints (`13.9 KB` / `32 B` / `22.1 KB` inside `48 KiB` L1), `89.58%` valve skip, and measured speedups (`447x-780x` parallel; `94x-181x` single-thread — report exact Table from both Stage-1 report and reproduced repo run honestly!).
8. **7. Bare-Metal C++20 Stage-2 Neural Experiments and Honest Failure Peeling** — Full 5-seed AVX-512 real neural training from scratch (`12.13s` wall time, `73,312` / `61,392` params, strictly disjoint deduplicated splits `10,240/2,560` and `20,480/5,120`, `1.19 MiB` / `1.21 MiB` L2 hot working sets):
   - **Experiment N1 (Learned Bidirectional Modular Denoiser):** `-51.80%` violation reduction vs irreversible (`47.00% -> 22.66%`), `-63.39%` vs matched exact-budget random-reset, `40.94%` skip, `5/5` seeds (`two-sided p = 0.0625`), `147/2560` fully valid sequences, `0/2560` exact hidden targets.
   - **Experiment N2 (Learned Continuous Velocity Field):** `-29.84%` NFE=8 MSE (`5/5` seeds), NFE=16 MSE drop (`0.0184 -> 0.0105`), `sliced W2: 0.0957 -> 0.0805` vs overdamped negative control `0.4694`.
   - **7.3 Forensic Peeling of the Two Stage-2 Surprises (Four-Test Sieve, 537,983 Exact Checks):**
     - *Surprise A (Committed-Token Churn Gate Failure):* Exact breakdown of `15,775` Full flips vs `3,009` unhysteretic (`5,916` repair, `4,068` neutral, `5,791` regress; `0` latch revocations; `7,345` flips above endpoint Hamming distance; `ceil(positive V drop / 2)` complete-start lower bound; row-only exploratory replay reaches `2,560/2,560` public validity at `5,561` flips and `1` hidden target). Explicitly keep anti-chatter open!
     - *Surprise B (Curvature and Curl Paradox):* Exact `M3` min-jerk clock identity (`s'(1/2) = 15/8` amplifies absolute midpoint Jacobian scale while straight `M3` has zero geometric turn), showing normalized midpoint skew fraction actually FELL (`0.038047 -> 0.028857`, `-24.15%`), yet equal-arc geometric turning genuinely ROSE (`0.003124 -> 0.012242`)! Explicitly keep general neural laminarization open!
9. **8. Practical Utility, Concrete Unlocks, and Estimated Scenario Gains** — Dedicated high-value section strictly separating **Verified Measured Results** from **Explicitly Tagged Modeled / Unmeasured Hypotheses** (with explicit arithmetic/assumptions and concrete falsifiable verification tests!) across:
   - Structured / constrained discrete diffusion decoding (code, math, JSON, planning on Dream/MDLM/BD3LM)
   - Low-NFE continuous flow matching & PDE surrogate transport (DiT / SiT / Poseidon)
   - Bare-metal C++20 / SRAM-resident inference & RL stacks (avoiding Python/framework overhead and the `128x` L1->HBM cliff)
   - External codec architectures (`K >= 2`) for multi-step diffusion models
   - Cross-domain geometric duality with RMSNorm Transformer quantisation (Paper 2)
10. **9. Scope, Limitations, and Open Problems** — Honest accounting: generated synthetic tasks in Stage-2, 5 seeds (`two-sided p = 0.0625`), CPU-only benchmarks (GPU kernels remain future work), failed anti-chatter gate, genuine equal-arc turn increase in N2, open generalization to natural language dLLMs and physical Navier-Stokes PDEs.
11. **10. Conclusion**
12. **Data & Code Availability** (pointing cleanly to `https://github.com/Moissanite-Labs/diffusion`!) + **References** (clean, verified real bibliography in `references.bib` — ZERO fabricated citations!).

### Requirement D: Publication-Grade Figures (4 Clean Vector SVGs, ZERO Em Dashes!)
Write `generate_figures.py` producing 4 crisp, publication-grade SVG figures in `paper3_diffusion_dssc/figures/` matching Paper 2 v3's clean academic aesthetic:
1. `fig_01_dssc_scan_cycle.svg`: Canonical 6-stage synchronous scan cycle + training/inference boundary + 435-pair ordering audit (`210` unequal witnesses vs `225` agreements).
2. `fig_02_relaminarization_4ops.svg`: The 4-operator relaminarization spectrum/geometry comparison (bypass amplification `13/2` vs naive symmetrization `7/4` vs Reynolds-Orr `7/8`; `p=2` hyperviscosity `86x` vs `6x`; Honeycomb transverse projection dual to RMSNorm radial killer).
3. `fig_03_silicon_mirror_cliff.svg`: Memory-tier energy cliff (`Reg=1, L1=5, L2=20, HBM=640`, `128x` jump), external codec crossover `K* = 3/2`, and Stage-1 C++20 speedups (`94x-181x` 1-thread; `447x-780x` parallel) + `89.58%` valve skip.
4. `fig_04_stage2_neural_audit.svg`: Real 5-seed C++20 neural outcomes & honest failure peel (N1 violation rates across all 5 arms + `5,916 / 4,068 / 5,791` flip partition; N2 endpoint MSE & `sliced W2` drop vs skew fraction drop `0.0380 -> 0.0289` and equal-arc turn rise `0.0031 -> 0.0122`).

### Requirement E: Mandatory `apros` + `clean-writing` v1.9.2 + Zero Em Dashes + Zero Internal IDs + Fail-Closed Gate
- Write strictly in Raz's voice (`apros` + `clean-writing.md`): direct, causally dense, British spelling (`normalisation`, `minimising`, `generalisation`, `behaviour`, `quantiser`, `relaminarisation` — keep British spelling completely consistent across all prose, headings, and figure labels!).
- **ZERO EM DASHES (`—`, U+2014, `---` in TeX, `&mdash;`, `\textemdash`)** across `.md`, `.tex`, `.html`, `.pdf`, `.json`, `TITLE_OPTIONS.md`, and EVERY `.svg`!
- **ZERO internal IDs** (`Track S*`, `EXP-*`, `LPI-*`, `W18`, `W19`, `W20`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`) and **ZERO `[REDACTED_SECRET:unix_home_path]` host paths**! (Use clean human names like `Gate N1-2 (committed-token churn)` instead of `KG-N1-2`, and `Suite A / Suite B1 / Suite B2` / `Experiment N1 / Experiment N2`!)
- Build `paper.md`, `paper.tex`, `paper_print.html`, `paper.pdf`, `cover.jpg`, `TITLE_OPTIONS.md`, `ALPHAXIV_PAPER3_META.json` cleanly.
- Run fail-closed `verify_apros_gate.py --dupes` across EVERY single output:
  ```bash
  PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.tex" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper_print.html" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.pdf" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md" \
    "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/figures/"*.svg
  ```
  MUST EXIT `0` (`0` violations)!
- Run PyMuPDF (`fitz`) verification confirming non-empty pages, `0` `\u2014` characters, `0` internal IDs, `0` `/home/` paths, and clean layout.

## 3. HARD STOP — DO NOT PUBLISH!
- **DO NOT upload to AlphaXiv, DO NOT push to GitHub, and DO NOT touch `Moissanite-Labs/interp#37`.**

## 4. Deliverable Receipt (`<=18 lines`)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER3_DRAFT.md`:
- Lead title + path to `TITLE_OPTIONS.md`
- Exact paths + SHA-256 of `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_PAPER3_META.json`
- PDF pages, word count, figure count (`4`), PyMuPDF em-dash count (`0`), internal-ID grep count (`0`)
- Exact exit code (`0`) of `verify_apros_gate.py --dupes` across all staged files
- Short 3-line summary of abstract hook, honest failure coverage, and Scenario Gains table.
