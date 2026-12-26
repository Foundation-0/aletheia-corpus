# W18-P2 — Stage 2 Frontier Review of New Interpretability Headline Paper (`codex/gpt-6.3-astra`)

## Role & Mandate
You are performing the **Stage 2 Frontier Mathematical, Empirical, and Citation Referee Audit** (`codex/gpt-6.3-astra`) on our new headline interpretability research paper (`Moissanite-Labs/interp` + AlphaXiv submission).

Stage 1 (`mistral-5-0-nano`) drafted:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/references.bib`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/CITATION_AUDIT_W18P1.md`

Since Stage 1 finished, **`W18-A5C`** completed the full 10×-accelerated **`3× R4` byte-identical** Base (`B`) AND Instruct (`I`) quantization replication + unconstrained **`0.35–1.00`** 2-bit clipping grid + `ACT_EGAMMA_CAL` logit-norm/entropy diagnostics!

**CRITICAL:** You are strictly the **Stage 2 Frontier Reviewer**. Do **NOT** rewrite the prose style yet (Stage 3 `mistral-5-0-flash` + `apros` will integrate your fixes and polish the prose). Your job is to produce an exhaustive, airtight, publication-grade referee report with **exact verified numbers, exact replacement equations/proofs, exact verified BibTeX additions, and concrete structural/methodological fixes** so Stage 3 can execute with zero guesswork.

## Primary Sources You MUST Audit Against (Read Primary JSONs & Receipts — Never Trust Summary Text Blindly!)
1. Paper draft files:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.tex`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/references.bib`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/CITATION_AUDIT_W18P1.md`
2. Newly completed **`W18-A5C`** complete `B + I` `3× R4` results:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5C_COMPLETE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18A5C_COMPLETE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18a5c_results_complete.json`
3. Prior verified experimental receipts & peels:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A_VALUE27_SEGMENT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18A5_SILIQUANT_CIRCUIT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W17B_CHAINSEARCH_PORTAL.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_LXE2_SIBLINGS_AND_SOP26.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_LXE2_SIBLINGS_DEEP.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ML_BREAKTHROUGHS_WRITEUP_V16.md` (check exact narrative & claims; verify every number against JSON/receipts!)

## Mandatory 7-Point Frontier Referee Checklist
1. **Complete Numerical Reconciliation (`0` Tolerance for Drift):**
   - Check EVERY number printed in `paper.tex` and `paper.md` (tables, inline statistics, margins, accuracies, KL divergences, perplexities, layer indices, sample sizes, p-values, SHA-256 verification status) against primary JSONs/receipts.
   - Provide **complete, ready-to-drop LaTeX & Markdown replacement tables** resolving all 4 `[PENDING_W18A5C_REPLICATION]` slots with the verified **`W18-A5C` Base (`B`) AND Instruct (`I`) `3× R4`** results, including:
     - Isolated `L24–27` Gate vs Value (`3-bit` & `2-bit`) on BOTH `B` and `I`
     - Equal-bit `E2` `L24–27` (`3.0 bpw`: `G3_V3`, `G4_V2`, `G2_V4`, `SURG`, `INV`; `4.0 bpw`: `G4_V4`, `G5_V3`, `G3_V5`) on BOTH `B` and `I`
     - `E3` `L27 W_down` (`3-bit` and `2-bit` legacy `0.65–1.00` AND unconstrained `0.35–1.00`!) on BOTH `B` and `I`
     - `ACT_EGAMMA_CAL` logit-norm / entropy damping diagnosis (explaining honestly why PPL drops below FP32 while KL rises, or whatever `W18-A5C` found!)
   - Explicitly flag any divergence between `B` and `I` (never hide or smooth away a partial replication!).
2. **Mathematical & Proof Rigor Audit:**
   - Audit the **Affine-Segment Convexity Theorem** in `paper.tex`: check every hypothesis, sign, edge case, and proof step. Tighten any informal step so a hostile referee cannot puncture it.
   - Evaluate and draft **2 crisp formal Lemmas/Propositions with airtight proofs** (if empirically & mathematically justified by `W18-A5C`):
     - **Proposition (Bit-Allocation Convexity Barrier):** Under uniform scalar quantization variance $\sigma^2(b) \propto 2^{-2b}$, splitting $(b,b) \to (b+1, b-1)$ inflates total variance across two matched-sensitivity blocks by $(2^{-2} + 2^2)/2 = 17/8 = 2.125\times$, requiring sensitivity ratio $S_1/S_2 > 4$ (specifically $\frac{1}{4} S_1 + 4 S_2 < S_1 + S_2 \iff S_1 > 4 S_2$) to beat uniform allocation! Verify the exact algebra and state the exact assumptions (uncorrelated quantization error, quadratic loss approximation, equal block sizes)!
     - **Proposition (Final-Layer Logit-Space Metric & Gain-Weighted Gram Form):** Exact derivation showing why perturbation $\Delta W_{\mathrm{down}}^{(L-1)}$ induces logit covariance $\Delta z = E \Gamma \Delta W_{\mathrm{down}}^{(L-1)} a_{L-1}$ (where $\Gamma$ is final RMSNorm gain and $E$ is unembedding), why the resulting quadratic KL surrogate factors via $G_{E\Gamma} = \Gamma E^\top E \Gamma$ and activation covariance $\Sigma_a = \mathbb{E}[a a^\top]$, and why clipping scale $\alpha$ trades variance against bias/logit-norm shrinkage!
3. **Causal / Methodological & Scope Honesty Audit:**
   - Check every claim for overclaiming: explicitly distinguish what is **proven** (exact algebraic/convexity theorems), what is **causally established on Qwen2.5-0.5B Base & Instruct** (`142`-prompt arithmetic + prose suite, exact `3× R4` deterministic CPU replay), and what remains **open / single-family scope** (scaling to `7B–70B+`, non-Qwen architectures, non-SwiGLU MLPs, GPU fused-kernel speedups).
   - Check that negative results and falsifications (e.g., collapse of both naive Gate/Value stories on `E1`, `SURG` losing to `INV`, `G4/V2` failing on prose KL due to the $4:1$ bit-convexity threshold, `ACT_EGAMMA_CAL` PPL-vs-KL tradeoff) are foregrounded as core scientific findings rather than buried!
4. **Portal Citation Completeness & Accuracy Audit:**
   - Verify all 26 existing BibTeX entries in `references.bib` against local snapshots.
   - Check if **`lxe/qfnx`** (independent discovery of higher precision `k2=10` on late `down_proj` vs `8` elsewhere — direct external corroboration of our `L27 W_down` finding!), **`lxe/q4x`**, **`epoch.ai` NanoGPT Speedrun**, and any other high-signal PI portals from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/` should be added with exact verified BibTeX entries (read local snapshots ONLY — ZERO fabricated citations!).
   - Check that all URLs for our own Moissanite-Labs repos use the clean renamed `Moissanite-Labs/interp` (and note old name `transverse-interp` only if strictly needed, or use clean `Moissanite-Labs/interp` and `Moissanite-Labs/quant`!).
5. **Figure & Visual Plan for Stage 3:**
   - Specify **4 concrete, high-impact, publication-grade figures** (`fig_01` to `fig_04`) that Stage 3 (`mistral-5-0-flash`) should generate directly from the verified JSON files (exact JSON source paths, axes, curves/bars, annotations, and captions!):
     - e.g., `fig_01`: Double dissociation & 5-point `Value 27` affine-segment interpolation curve (`B` vs `I`)
     - `fig_02`: `L24–27` Gate vs Value isolated & equal-bit `E2` bit-allocation asymmetry vs the exact `4:1` convexity frontier (`B` & `I`)
     - `fig_03`: `L27 W_down` 2-bit clipping curve across the full `0.35–1.00` range (showing the `0.65` grid wall vs the unconstrained optimum, comparing `RTN_MAX`, `FROB_MSE`, `RAW_E_GRAM`, `GAIN_EGAMMA_GRAM`, `ACT_EGAMMA_CAL` on `B` & `I`)
     - `fig_04`: `ACT_EGAMMA_CAL` PPL vs KL vs logit norm `||z||_2` / entropy phase diagram (`B` & `I`)
6. **External Hygiene & Publication Readiness Audit:**
   - Confirm ZERO internal campaign IDs (`W#-X`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), ZERO `/home/` paths, ZERO model/CLI self-mentions inside the scientific body (AI disclosure goes strictly into AlphaXiv metadata, never leaking into results).
   - Check author block (`Ahraz Arifuddin` / `Moissanite Labs`), title sharpness (punchy, memorable, accurate headline title!), abstract clarity, and section flow.
7. **Prioritized Stage-3 Action List:**
   - Rank every finding (`CRITICAL`, `MAJOR`, `MINOR`) with concrete, unambiguous edit instructions for Stage 3 (`mistral-5-0-flash` + `apros`).

## Outputs Required
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/REVIEW_W18P2_ASTRA63.md` — full frontier referee report with verified replacement tables, exact theorem/proposition proofs, verified BibTeX additions, 4-figure spec, and prioritized Stage-3 checklist.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18P2_ASTRA_REVIEW.md` — strictly **`<= 18 lines`** summarizing: verdict (`ACCEPT_WITH_REVISIONS` / `MAJOR_REVISIONS`), counts of `CRITICAL`/`MAJOR`/`MINOR` findings, exact `W18-A5C` `B + I` headline numbers verified, proof/citation audit verdict, and readiness for Stage 3 (`mistral-5-0-flash` + `apros`).
