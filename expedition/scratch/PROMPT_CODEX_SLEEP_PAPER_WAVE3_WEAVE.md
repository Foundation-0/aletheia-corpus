# Task: Weave Wave-2 & Wave-3 Exact-Operator Breakthroughs into Local `sleep_paper` Draft (Unpublished)

You are updating the local manuscript draft in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht` on its existing branch **`feat/exact-operator-braid-weave`**.

## Hard Constraints (Zero Exceptions)
1. **DO NOT PUBLISH TO ALPHAXIV!** Leave **`ALPHAXIV_PUBLISHED=NO`**. Do NOT call any AlphaXiv publish/upload tools or scripts, and do NOT push to `main` (leave `PUSHED=NO`, local commit only on `feat/exact-operator-braid-weave`).
2. **Strict `apros` Voice & Hygiene Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before editing any manuscript prose. Author commit as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `TANGENTIAL-*`, `Braid 1/2/3`, `#45xx`, `PR #102`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in `.tex`, `.bib`, comments, or PDF metadata!
3. **Typography & PDF Defect Prevention:** Maintain the exact A4 `163 mm` single-column layout (`23.5 mm` side margins) and guarantee:
   - **`0` total / `0` severe overfull `\hbox`** in the LaTeX `.log`,
   - **`0` unresolved citations or undefined references** (`??` count = `0`),
   - **`3/3` byte-identical deterministic PDF/certificate verification** (where applicable),
   - **`SAFETY_SCAN=PASS (0 findings)`** on both `sleep_paper/` AND extracted `pdftotext` + `pdfinfo`!
4. **Resource Caps:** CPU-only (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.

## Local Primary Receipts to Read First (Verbatim Truth — Never Invent Numbers!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sleep_paper_wave2_weave_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml12_asym_kv_quant_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml13_weight_edit_commutator_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml14_moe_router_caustics_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml15_quant_training_ns_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential02_ncs_jordan_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential03_photonic_passivity_ep_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential04_ipm_lapack_118bus_receipt.txt`

## Exact Scientific Content to Weave Concisely & Rigorously into `PAPER_DRAFT.tex`
Preserve all existing verified theorems, tables, and citations intact (currently `20` pages, `44` citations), and integrate a crisp, mathematically tight synthesis of these newly certified exact-operator results (including explicit scope & honest counterexamples!):

1. **Asymmetric KV-Cache Quantization & Paged-KV Admission (`b_K` vs `b_V`):**
   - Exact tangent crossover $A > 4^r B$ and finite nonlinear IPR boundary $A_b - A_{b+r} > C 4^{-b}(4^r P_{b+r} - P_b)$, honest counterexamples refuting blanket $b_K > b_V$ (flat `(1,9,49)/1024`, merged keys `(169,49,25)/9216`, crossover cell $f < 1/16$ vs $f > 5/32$), whole-DP `0/270` overflows vs nearest/floor/fluid `252/269/252`, and `24`-seed `FWHT` outperforming raw/channel/PCA while stale PCA triggers `490` winner flips.
2. **Multi-Adapter Weight-Edit Gram, Schur Projection & Quantization Commutators:**
   - Exact metric Gram $\mathcal{M}_{ij} = \operatorname{tr}(L \Delta W_i G \Delta W_j^\top)$ ($\sqrt{2}$ cut at $3 - 2\sqrt{2}$), right/Euclidean/two-sided projection losses (`49/5, 14, 109/2`), TIES (`17` vs `5/4` vs `1`) and DARE ($\frac{p}{1-p}\sum \text{diag-energy}$) refutations, dual fused-vs-separate quantization witnesses (`u = 1/32`), signed carry width $b+f+\lfloor\log_2(\sum \operatorname{rank}_i 2^{\mathrm{shift}_i})\rfloor$, looped-block Frechet amplification (`4T binom(T,3)`), and `24`-seed ridge-Schur (`G_b + aI`) `INT4` rescue (`68.01 -> 17.49`).
3. **MoE Router Quantization Caustics & Basis-Mismatch Discovery:**
   - Exact top-$k$ router box radius, discontinuous swap jump $p_k\|E_i-E_j\|_2$, `8/2` vs `4/4` threshold `401/29801` + safe-`INT2` counterexample (`4/49, 1/441, 0`), FIFO capacity-cascade regret (`45 -> 1/1024` exact DP across `1,536` optima), AND the honest **per-row vs `FWHT` basis-mismatch finding** (per-row scaling beat raw/`FWHT`/`PCA` across all four formats on `24`-seed MoE routers because cross-row norm spread dominates intra-row outliers — sharpening the exact applicability domain of `FWHT`!).
4. **Low-Precision Training Caustics (RTN-vs-SR, Muon Newton–Schulz & AdamW):**
   - Exact RTN vs SR crossover ($h=1$ ceiling, $h=2/3$ switch, `9/16:3/16` vs `1/16:29/112` + zero-start counterexample), exact Muon quintic escape root $\sigma_{\mathrm{esc}} = \sqrt{(9550+\sqrt{11746472})/8126} \in (1.26372, 1.26373)$ (`0/96` repeated-cap rescue vs single-cap `17/96` `FP8` & `66/96` `FP4`), and AdamW `log8` vs `FP8`/`INT8` denominator cliff (`1,562,501x` at $v=2^{-12}$, `log8` `.076272` vs `FP8` `1988.14` on ill-conditioned spectra, while `INT8` beats `log8` `23/24` on isotropic spectra).
5. **Cross-Domain Matrix Conditioning & Non-Commuting Stability Synthesis:**
   - Concise remark/table connecting the exact same operators across physical/numerical systems: non-commuting $FK \ne KF$ second-moment $p_{\max}$ collapse (`4/5 -> 11/16`, $\det(I-M_2) = -99/1024$, warning against diagonal-only dropout ceilings in multi-branch looped networks), $\mathbb{Q}[i]$ Cayley passivity domain guards (`0/2048` vs `FP4` `5/4`), and live `LAPACK` `dpotrf`/`dsyevd` disagreements on strictly exact-$\mathbb{Q}$ SPD matrices (`33/9` pass-negative, `36/34` fail-positive, `23/1` `SciPy` vs lower `POTRF`).

## Compilation, Audit & Receipt
1. Recompile `sleep_paper/PAPER_DRAFT.pdf` cleanly (full BibTeX + multi-pass `pdflatex`).
2. Confirm **`OVERFULL_HBOX_TOTAL=0`**, **`OVERFULL_HBOX_SEVERE=0`**, **`UNRESOLVED_CITATIONS=0`**, **`UNDEFINED_REFS=0`**, **`QUESTION_PAIRS=0`**.
3. Run `$HOME/.local/bin/aletheia audit-check sleep_paper/ --safety-scan` AND scan extracted `pdftotext` + `pdfinfo` (`0` findings, `0` internal IDs, `0` host paths, `0` AI vendor names).
4. Commit cleanly on local branch `feat/exact-operator-braid-weave` (`Ahraz Arifuddin <shahid@askaconsult.com>`). Keep working tree clean, `PUSHED=NO`, **`ALPHAXIV_PUBLISHED=NO`**.
5. Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sleep_paper_wave3_weave_receipt.txt`.
