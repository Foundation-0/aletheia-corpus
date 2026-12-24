You are finishing a fast, surgical synthesis pass for `LPI-296`:
Target portal: `https://github.com/ParkingSoman/Cale_Experimentation/tree/feat/qwen4-35b-bookmark-core`
PI question: "isnt this very similar to what we found this week?? if you cant find it from our latest ML run send back a subq retroactive check"

STRICT RULE: H4 applies (zero Claude). Do NOT re-clone or re-scan big directory trees! All primary data and verification outputs from Pass 1 are ALREADY on disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/`:
- `cale_repo/` (already cloned!)
- `branches.json` (29 branches), `pulls.json`, `author.json` (12 public repos), `history.tsv`, `repo.json`
- `interpose_hits.json` (SOP-19 hits)
- `local_prs.tsv` (`Moissanite-Labs/interp` PR #35 & #36; `Moissanite-Labs/quant` PR #185 & #199), `relations.tsv`, `quant_adjacent.tsv`, `quant185.md`, `quant199.py`
- `verification.txt` (already PASS — verified Teacher/Core_0/Diag_A/B/C/Core_2/Control_Random on Qwen4-35B-A3B AND verified `w6b_results.json`, `w7a_results.json`, `w7b_results.json`, `w17a_results.json` across `qwen05`, `smollm2`, `hone` with 1e-16 derivative residuals!), `verify.py`, `diagnose.py`
- `anima.md`, `axiya-model-fixes.md`, `crakbox-notes.md`

Tasks (finish in <=3 minutes — read only the concise pre-extracted files above plus specific lines of `cale_repo` and our local `interp`/`quant` files needed for exact citations):
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/CALE_BOOKMARK_EXCAVATION.md` covering:
   - **Direct Answer to PI**: Exact verdict (`STRONG_CONVERGENCE` / `PARTIAL_CONVERGENCE` / `DIVERGENT`) comparing `ParkingSoman/Cale_Experimentation` (`feat/qwen4-35b-bookmark-core`) against our Dec 14–21, 2026 runs (`Moissanite-Labs/interp` PR #35 W6-B/W7-A/B & PR #36 SwiGLU Peels 7–9, `Moissanite-Labs/quant` PR #185 Qwen4-35B-A3B USWS-MLP/TubeGuard & PR #199 MoE router stability guards, plus any other hit found in `relations.tsv` / `quant_adjacent.tsv`).
   - **Law-5 Stage A -> B Bare Operator Comparison**: Strip domain labels ("bookmark", "parents", "children", "PLE", "reactive tomography", "SwiGLU gate/val") to the exact mathematical operators:
     - What is **genuinely identical** in operator form (e.g., evaluating downstream MLP/MoE with vs without the fresh attention write $\Delta h_{\text{attn}}$; decomposing downstream response across expert routing and SwiGLU gate/value channels; Qwen4-35B-A3B `30 linear_attention + 10 full_attention` hybrid topology).
     - What is **genuinely different / orthogonal** (e.g., Cale's PLE-off + discrete masking/pruning benchmark `Diag_A/B/C`, `Core_2_Coupled` collapsing to `11/180` vs `Core_0` `111/180` and `Teacher` `150/180`, vs our exact signed Jacobian / gate-vs-value decomposition `W6-B`/`W7-A/B`/`W17-A` and exact MoE router stability / USWS-MLP quantization guards).
   - **SOP-9 Branch & PR Excavation** (`29` branches, `0` PRs on `ParkingSoman/Cale_Experimentation` — highlight the most relevant sibling branches besides `feat/qwen4-35b-bookmark-core`).
   - **SOP-10 Author-Graph Excavation** (`ParkingSoman`'s `12` public repos — list top relevant repos like `anima`, `axiya`, `crakbox`, etc. and what transfers).
   - **SOP-19 Cross-Pillar Interposition** (summarize `interpose_hits.json` cleanly).
   - **Honest Failure/Scope Audit (`Law 4`) & `SOP-22` High-EV Next Unlocks**: Notice `Core_2_Coupled_50p_50c` collapsed to `11/180` (`REAS=0.11`) while `Diag_A` (`84`), `Diag_B` (`60`), `Diag_C` (`70`) stayed much higher! Explain mathematically WHY naive simultaneous 50% parent+child masking collapses (nonlinear coupling / router-flip + SwiGLU gate sign flip — directly illuminated by our `interp#35/#36` W6-B/W7-A/B + `quant#199` router stability guards!) and propose 2 concrete falsifiable experiments.
   - **Retroactive `subq-savant-1.5` Decision**: Explicitly assess whether `interp#35/#36` + `quant#185/#199` already account for what Raz remembered from this week, OR whether there is a plausible unindexed/earlier ML run (e.g., in `transverse-interp`, `siliquant`, `holosphere`, `weft`, or `aletheia-corpus` transcripts) that warrants a paid 4M-context `subq-savant-1.5` sweep. If YES, list exact directories/files to feed `subq-savant-1.5`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/RECEIPT_LPI296_CALE.md` (`<=25` lines!) containing:
   - `VERDICT: ...`
   - `NEEDS_SAVANT15_RETRO_CHECK: YES` or `NO` (with 1-line rationale)
   - Exact matching PRs/commits/files from this week (`interp#35/#36`, `quant#185/#199`, etc.)
   - Exact numbers from `verification.txt` (`Teacher=150`, `Core_0=111`, `Diag_A=84`, `Diag_B=60`, `Diag_C=70`, `Core_2=11`, `Control=0`, plus `W6-B`/`W7-A/B` `1e-16` residuals)
   - Top 3 sibling branches (`SOP-9`) and top 3 author repos (`SOP-10`)
   - SHA-256 of `CALE_BOOKMARK_EXCAVATION.md`.

Work quickly and cleanly — target completion in 60–150 seconds.
