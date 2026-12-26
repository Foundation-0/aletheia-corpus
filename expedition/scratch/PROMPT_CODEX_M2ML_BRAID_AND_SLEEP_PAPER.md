# Autonomous `SOP-22b` Cross-Bridge Braiding + `sleep_paper` Full Integration & PDF Layout Verification

You are an autonomous non-Claude mathematical ML theorist & technical author (`H4`-strict: ZERO Claude tools/APIs) performing two coupled, high-value tasks while respecting all repository & verification laws:

## PART A — `SOP-22b` Cross-Bridge Braiding of ALL Surviving `M2ML-01..08` Theorems
Read these 4 exact receipts first (do NOT edit shared ledgers `cartography/*.md` or `verification/AUDIT_LOG.md`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_consolidation_receipt.txt` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_haynsworth_pcwsc/SLEEP_PAPER_SECTION_WEAVE.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml04_isp_asafe_receipt.txt`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt`

Design and run an exact-$\mathbb{Q}$ / exact-integer + lightweight multi-seed CPU (`20` seeds, `< 100 MiB` peak RSS, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) **braided verification & destructive-interference suite** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_all/` testing THREE coupled braids AND explicitly searching for **destructive interference / cancellation failures** (`Law 3/4/5`):

1. **Braid 1 (`M2ML-01/05` $\times$ `M2ML-02` $\times$ `M2ML-08a` — Exact Risk-vs-PSD Phase Transition & FWHT Shift):**
   - Compare risk-optimal PC-WSC damping $a^*(b) = A_{\max}^2 / (3 \cdot 4^b s)$ (`M2ML-01/05`) against the exact 7-format+INT Wilkinson PSD ejection floor $a_{\min}(\text{fmt})$ (`M2ML-02`).
   - Prove the exact closed-form crossover inequality separating:
     - *Safe-Optimal Regime* ($a^*(b) > a_{\min}$: MSE-optimal damping already ejects the Hessian from the quantized Wilkinson caustic tube), vs
     - *Caustic-Collision Regime* ($a^*(b) \le a_{\min}$: MSE-optimal damping still suffers storage non-PD collapse unless floored at $\max(a^*(b), a_{\min})$, incurring exact calculable excess risk $R(a_{\min}) - R(a^*)$!).
   - Couple in `M2ML-08a`'s exact FWHT+random-sign variance law $\mathbb{E}\operatorname{Var}_i((HDx)^2) = 2(\|x\|_2^4 - \|x\|_4^4)/d^2$: quantify exactly when FWHT shrinks $A_{\max}$ (spiky spectra) vs inflates it (flat spectra — **destructive interference check!**) and shifts the crossover boundary!
2. **Braid 2 (`M2ML-02` $\times$ `M2ML-03` $\times$ `M2ML-06` — Minimum-Bit Exact Argmax-Preservation Certificate):**
   - Couple `M2ML-03`'s exact weighted simplex DP bit allocator ($\sum w_i b_i \le T$, `0` overflow), `M2ML-02`'s sharp per-rival logit-margin box $B = \sum_k |x_k|(\delta_{ik}+\delta_{jk})$, and `M2ML-06`'s exact tropical hull label-stability radius $\delta_j = \operatorname{dist}_\infty(p_j, \operatorname{conv}(\text{rivals}) + \text{downward ray})/2$.
   - Prove an exact **necessary & sufficient / certified bit-budget threshold** $T_{\min}^{\text{cert}}$ guaranteeing zero argmax flips across a multi-piece linear / quantized classifier, AND test `M2ML-03`'s aligned accumulator width $B = b + f + g$ to verify whether naive `b + f` accumulation flips tropical ties while `b + f + g` preserves 100% of argmax decisions! Test honestly where nonconvexity or correlated noise breaks the separable box bound (destructive interference / tightness gap!).
3. **Braid 3 (`M2ML-01/05` $\times$ `M2ML-04` $\times$ `M2ML-07` — Subspace-Shielded Schur Sleep Consolidation & Destructive-Interference Audit):**
   - Couple `M2ML-04`'s right-projected weight edit `XN` (`N = I - P`, exact `EP = 0`) with `M2ML-01/05`'s Haynsworth block Schur split $q_M = y^\top S_D y + \|x + U y\|_A^2$ (with $A$ = protected subspace Hessian, $D$ = edited complement Hessian, $B$ = cross-block coupling).
   - Derive the exact `iff` condition under which right-projected editing `XN` and Haynsworth block-Schur sleep consolidation **compose cleanly with zero cross-block interference** ($B = 0$ / $U = 0$ orthogonality), vs the exact cross-block drift energy $\|U y\|_A^2$ induced when $B \ne 0$ (**destructive interference quantification!**), and test whether adaptive trifferent probes (`M2ML-07`: $R = \sum[(u_i-v_i)(v_i-w_i)(w_i-u_i)]^2/4$) separate colliding vs non-colliding edit directions with fewer probes than random ternary probes!

- Write a standalone, zero-bare-assert exact verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_all/verify_m2ml_braids.py` + `CERT.json` + `SHA256SUMS` + `SOP27_WHY_PEEL_M2ML_BRAIDS.md` (`L0 -> L5` to bedrock, `U-1..U-5`, explicit `BEDROCK_MARKER: YES`).
- Run **3x `-I` byte-identical parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), >=10 adversarial negative controls & source mutation kills, and `$HOME/.local/bin/aletheia audit-check --safety-scan` (`0` findings, `PASS`).
- Ship the braid theorem package & verifier cleanly to `Foundation-0/f0` (clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0_m2ml_braids`, branch `feat/exact-operator-ml-braids`, dedicated conflict-free subdir `experiments/exact_operator_ml_braids/`, check open PRs so zero conflict with `#96/#97/#98`, push, open PR via `--body-file - <<'EOF'`, verify CI PASS, comment on `Foundation-0/f0#82`, and `rm -rf` the clone!).

## PART B — Weave ALL Surviving Theorems & Portals into `sleep_paper` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht`) — DRAFT & PDF CHECK ONLY!
1. **First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`!** Every sentence of paper prose MUST match Ahraz Arifuddin's voice (crisp, conceptually dense, direct causal structure, British spelling where consistent with existing manuscript, explicit scope/obstruction honesty, ZERO stock AI phrasing, ZERO internal IDs like `M2ML-*`/`LPI-*`/`SOP-*`/`Track S*`/`EXP-*`/`CS-*`, ZERO host paths, ZERO AI vendor/model names).
2. **Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht`:**
   - Check `git status`, `git branch -a`, `git remote -v`, and existing `.tex` / `.md` / PDF files.
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_sleep_paper.md` (if present) and recent portal summaries in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` via targeted `rg -n` for `FERN|ikey|EvolvingInfra|weight-edit-files|nibbling|2609.15552|2604.06377|2510.09782` (DO NOT edit `frontier_portals.md`!).
   - Work cleanly on a new branch inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliquant-v33-sleep-fwht` (e.g., `feat/exact-operator-braid-weave` — DO NOT overwrite uncommitted files without inspecting; if working tree is clean, branch cleanly from HEAD; if dirty, inspect carefully and preserve all existing verified work!).
3. **Weave the New Verified Results Cleanly & Rigorously:**
   - Integrate the proved, verified results & honest obstructions from:
     - Haynsworth block Schur split, exact block-vs-isotropic regime boundary $u(m+t) < \ell(L+t)$, Woodbury–Tikhonov ceiling, and exact $4^{-b}$ replay damping $a^* = A_{\max}^2 / (3\cdot 4^b s)$ (`transverse-interp#26` / `SLEEP_PAPER_SECTION_WEAVE.md`),
     - 7-format+INT Wilkinson PSD caustic ejection floors & per-rival logit-margin box (`f0#96`),
     - Weighted simplex DP mixed-precision / paged KV admission & SNF binary-jet aligned accumulator bounds (`f0#97`),
     - Invariant-subspace right-projected weight edits (`NEP=0`/`EP=0`), `A_safe` monotone advantage, and nonlinear span-escape obstructions (`transverse-interp#27`),
     - Tropical Newton-polygon stability radius, trifferent ternary probe counts, and exact FWHT+random-sign variance $\mathbb{E}\operatorname{Var}_i((HDx)^2) = 2(\|x\|_2^4 - \|x\|_4^4)/d^2$ (`f0#98`),
     - Your new Part A Braid 1/2/3 phase-transition & destructive-interference theorems,
     - Concise, properly attributed Related Work / positioning against the new portals (`FERN-Looped-LM`, `ikey`, `EvolvingInfra`, `weight-edit-files`, `nibbling`, and the relevant arXiv preprints — strictly accurate, zero hallucinated citations!).
4. **Fix PDF Page-Fill & Long-Title Wrapping (Critical Quality Check!):**
   - Check the LaTeX class/geometry margins (`geometry`, `\textwidth`, title/section wrapping, `\sloppy` / `microtype` / `seqsplit` / `url` linebreaks, table widths) so the rendered PDF spans the full standard page cleanly with **ZERO compressed-column defect** and **ZERO text/title bleeding off the right margin**!
   - Compile the PDF locally (`pdflatex` / `latexmk` if available, keeping RAM low) and check the `.log` for fatal errors, undefined references/citations (`??`), and severe `Overfull \hbox` (`> 10pt`). Fix every severe overfull hbox!
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on modified/new paper files (`0` host paths, `0` internal IDs, `0` secrets).
   - **STRICTLY DO NOT publish to AlphaXiv, arXiv, or push to any 3rd-party repo!** Commit cleanly on the local feature branch (and if the repo has our own org remote under `Moissanite-Labs` or `siliconcordat`, you may push the feature branch & open a **Draft PR** for PI review — otherwise keep cleanly committed locally and note the exact branch/commit/PDF path in the receipt!).

## Final Receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_sleep_paper_receipt.txt`
Include: `VERDICT`, Braid 1/2/3 key exact theorems & destructive-interference findings, `BRAID_PR_URL`, `BRAID_COMMIT_SHA`, `VERIFY_3X_I`, `CERT_SHA256`, `SLEEP_PAPER_BRANCH`, `SLEEP_PAPER_COMMIT`, `SLEEP_PAPER_PDF_PATH`, `PDF_BUILD_STATUS`, `OVERFULL_HBOX_SEVERE`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER: YES`, `ALPHAXIV_PUBLISHED=NO`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
