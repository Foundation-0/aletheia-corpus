# Blinded European Independent Read-Only Audit — `VIBE-E40` (`Moissanite-Labs/siliquant#182` + `Moissanite-Labs/transverse-interp#16`)

- **Audit ID:** `VIBE-E40-TUBEGUARD-PR182-PR16-DEC14`
- **Date (UTC):** `2026-12-14 11:24Z`
- **Target PR #1:** [`Moissanite-Labs/siliquant#182`](https://github.com/Moissanite-Labs/siliquant/pull/182) (*Add Wilkinson tube unification, TubeGuard, and NVFP4 micro-block study*) — Branch `feat/wilkinson-tubeguard-unification` -> `main@065718fc48e6` | Head `6680a9dc5d912a9d81e75a140596885ad09c3087` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `1` commit, `13` added files, `+14,623` / `-0` lines, `561,151 B`, `WEIGHTS=0`)
- **Target PR #2:** [`Moissanite-Labs/transverse-interp#16`](https://github.com/Moissanite-Labs/transverse-interp/pull/16) (*Add Wilkinson tube electrical-to-neural-network research note*) — Branch `docs/wilkinson-tube-electrical-to-nn` -> `main@3ca85ce7b5fe` | Head `af44c7bee5e8bb5c70d88f54d085f986f7a1bad2` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `1` commit, `1` added file, `+166` / `-0` lines, `31,839 B`, `WEIGHTS=0`)
- **Blinded Reviewer Harness:** `vibe` (`3.2.1`) / `mistral-large-4-0` invoked via canonical plugin `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --thinking low --timeout 360 --read-only` (`--enabled-tools read_file`, `--max-turns 35`, `--time-limit 360`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`)
- **Blinding Guarantee (`SOP-11`):** Zero model, vendor, tier, or CLI names, zero internal IDs (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`), and zero host paths in blinded prompt (`6,541 B`, SHA-256 `6d58a0b4eaf9876abcf7900cd5e90cca273b020506e843576ee35f8e927c6b01`, mechanically verified `0` leaks).
- **Resource Envelope (`K-06`):** `$0` cloud spend, `0` local GPU, `0` local `lake build`, `0` local PyTorch, **`22.22 MiB`** peak child RSS across all offline 3-mode Python parity, mutation, and CPU golden checks (`0` `__pycache__`/`.pyc` artifacts).
- **Isolated Snapshot Lifecycle:** Exported exact `13` PR#182 files (`6680a9dc5d91`) + `1` PR#16 file (`af44c7bee5e8`) + `PR_182_BODY.md` (`29 L`, `5,764 B`) + `PR_16_BODY.md` (`18 L`, `2,614 B`) (`16` files, `14,836` lines, `601,368 B`) into read-only (`chmod -R a-w`) `$HOME/.cache/aletheia-snaps/tubeguard_pr182_audit/`, verified `0` git-blob-SHA mismatches vs GitHub PR APIs and `10/10 OK` `sha256sum -c SHA256SUMS`, then unlocked (`chmod -R u+w`) and purged completely post-verdict (`SNAPSHOT_REMOVED_OK`; parent dir retained sibling audit `silikernels_pr32_audit` untouched). Zero edits to local `Moissanite-Labs/siliquant` or `Moissanite-Labs/transverse-interp` checkouts (`git status --porcelain` empty on both).
- **Live GitHub Actions CI Status (checked `2026-12-14`):**
  - `Moissanite-Labs/siliquant#182`: **`14/14` GREEN** (`0` failing, `0` pending) — `verify-exact-q-and-receipts` (`3.11`/`3.12`/`3.13`), `cpu-parity-and-hygiene` (`3.11`/`3.12`/`3.13`), `3x Isolated Python Parity`, `CPU + ASan/UBSan + 3-Mode Python Parity`, `Gemma Ball Tests & Repo Checks`, `hub-check`, `CodeQL` + `3` `Analyze` jobs.
  - `Moissanite-Labs/transverse-interp#16`: **`9/9` GREEN** (`0` failing, `0` pending) — `hygiene-and-theory-python` (`3.11`/`3.12`/`3.13`), `empirical-arms-cpu-verify`, `lean436-formal-kernel`, `paper-assets-verify`, `CodeQL` + `2` `Analyze` jobs.

---

## 1. Verdict & Severity Summary

| Channel | Verdict | `BLOCKER (B)` | `MAJOR (M)` | `MINOR (m)` | `NIT (N)` | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`, RO)** | **`PASS_WITH_MINOR`** | `0` | `0` | `1` | `3` | `27` `file_system.read_file` calls (`0` bash/write), **`16/16`** unique staged files read (`100%` coverage across both PRs + both PR bodies), `rc=0`, `95.2 s` elapsed (`91.03 s` internal span). Caught `m1` (`H4`/`H5` collision), `N1`, `N2`, `N3`. |
| **Independent Offline Mechanical + Source Cross-Check** | **`PASS_WITH_MINOR`** | `0` | `0` | `4` | `4` | Confirmed `m1`, `N1`, `N2` (with deeper CUDA E4M3 underflow & single-sample NVML inspection) and additionally caught `m2` (`78%–81%` vs exact `75.7%–80.7%` + `STUDY.md:40` events-vs-flips conflation), `m3` (`3.64M` blocks per decile vs total), `m4` (inverted sign convention in Table A1), `N4`, `N5`; `22.22 MiB` peak RSS. |
| **Combined `VIBE-E40` Adjudication (Non-Overlapping Union)** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`4`** | **`5`** | **Zero mathematical, statistical, verifier, inference-observable-leak, or security blockers.** All headline empirical metrics, exact-$\mathbb{Q}$ witnesses (`W1`–`W6`), `6/6` + `6/6` Holm-Bonferroni corrections, NVML energy budgets, `10/10` mutations, and `23/23` CI checks pass. Safe to merge; quick prose polish on `m1`–`m4` recommended pre-merge or in an immediate follow-up. |

---

## 2. Staged File Manifest & Cryptographic Integrity (`14` PR Files + `2` PR Bodies)

Every PR file was verified bit-exact against both commit trees (`6680a9dc5d91`, `af44c7bee5e8`) and GitHub PR API blob SHA-1s (`mismatches.pr182 = 0`, `mismatches.pr16 = 0`). Inside `siliquant/studies/wilkinson-tubeguard-unification/`, `sha256sum -c SHA256SUMS` returned **`10/10 OK`** (`RC=0`, `0 B` stderr).

| Staged Path | Mode | Lines | Bytes | Git Blob SHA-1 (12) | SHA-256 (16) | In `SHA256SUMS` | Blinded Read (`vibe`) |
| --- | :---: | ---: | ---: | --- | --- | :---: | :---: |
| `siliquant/.github/workflows/verify-wilkinson-tubeguard.yml` | `100644` | `69` | `2,820` | `ebe32dcd01b5` | `b20ce7d8e582006b` | — | Direct (`1x`, full `69 L`) |
| `siliquant/docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md` | `100644` | `253` | `47,738` | `58e4480b1647` | `e069fee9caf48b8b` | — | Direct (`1x`, full `253 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/SHA256SUMS` | `100644` | `10` | `1,000` | `b00a4587e8c8` | `bdc73f5fa53121f6` | self | Direct (`1x`, full `10 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/STUDY.md` | `100644` | `61` | `8,536` | `ee29289efc8b` | `733ad6b19f920e0a` | `OK` | Direct (`1x`, full `61 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/brev_sm120_bench/golden_cpu_ref.py` | `100644` | `149` | `4,839` | `39f94e0132c6` | `76aaf5e642ff887f` | `OK` | Direct (`1x`, full `149 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/brev_sm120_bench/nvfp4_mcfwht_sm120.cu` | `100644` | `293` | `11,532` | `aa9f3df63b4e` | `8c8bbd696ce00cec` | `OK` | Direct (`1x`, full `293 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/brev_sm120_bench/run_brev_sm120_bench.sh` | `100755` | `41` | `2,052` | `43ef5c714019` | `6aa6fe4833f82153` | `OK` | Direct (`1x`, full `41 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/receipts/tubeguard_1a_siligoedel_receipt.json` | `100644` | `4,466` | `144,315` | `d7c77124de8d` | `d1db8ec925c514f8` | `OK` | Bounded (`5x`, `880 L` key sections) |
| `siliquant/studies/wilkinson-tubeguard-unification/receipts/tubeguard_1b_qwen4_moe_receipt.json` | `100644` | `5,726` | `177,291` | `4d66b3d873d3` | `8d2d3ba1e9def57a` | `OK` | Bounded (`3x`, `746 L` key sections) |
| `siliquant/studies/wilkinson-tubeguard-unification/scripts/run_tubeguard_1a_siligoedel.py` | `100644` | `1,565` | `69,718` | `da772eee3336` | `300c2b9402367636` | `OK` | Direct (`4x`, full `1,565 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/scripts/run_tubeguard_1b_qwen4_moe.py` | `100644` | `1,352` | `62,427` | `756e5e06256a` | `aa72c09fc7f067f7` | `OK` | Direct (`3x`, full `1,352 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/test_mutations.py` | `100644` | `151` | `5,292` | `f14c64023561` | `dd8b96d549206dc3` | `OK` | Direct (`1x`, full `151 L`) |
| `siliquant/studies/wilkinson-tubeguard-unification/verify_wilkinson_tubeguard.py` | `100644` | `487` | `23,591` | `c8b510bae994` | `2a7208b670fcc505` | `OK` | Direct (`1x`, full `487 L`) |
| `transverse-interp/research_notes/wilkinson_tube_electrical_to_nn.md` | `100644` | `166` | `31,839` | `598d3b639fbf` | `397309a0a8d66b28` | — | Direct (`1x`, full `166 L`) |
| `PR_182_BODY.md` *(staged PR #182 description)* | `100444` | `29` | `5,764` | — | `415ec22794872c4c` | — | Direct (`1x`, full `29 L`) |
| `PR_16_BODY.md` *(staged PR #16 description)* | `100444` | `18` | `2,614` | — | `74c61aeb0f265a09` | — | Direct (`1x`, full `18 L`) |

*Cross-PR Document Alignment:* `siliquant/docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md` and `transverse-interp/research_notes/wilkinson_tube_electrical_to_nn.md` are **byte-identical across lines 1–122 (Parts I–III)** and intentionally branch at line 124 (`siliquant` expands exact-$\mathbb{Q}$ formalization, full empirical tables, and Blackwell kernel spec; `transverse-interp` pairs Parts I–III with mechanistic interpretability Part IV and companion empirical summary Part V). *(Note: the blinded reviewer briefly called `docs/` a "strict superset" — in fact Parts I–III are verbatim identical while Part IV is repo-tailored.)*

---

## 3. Exact Numeric, Statistical, NVML & Code Cross-Check

### 3.1 Study 1A (`tubeguard_1a_siligoedel_receipt.json`, `A100-SXM4-80GB`)
- **Test A1 (`H1` — `PrincetonPLI/Goedel-Prover-V3` BF16, 16 layers 3-bit LDL):**
  - Layer 0 raw Hessian $\kappa(H_0) = 8.1223 \times 10^{20}$ (`8.12e20`); both FP64 and FP32 Cholesky fail at $a=0$ (`chol_failed_direct: true`, `1/64` layers).
  - Layer 0 exact $a_0^* = 0.082438$ (`0.0824`) cuts hMSE vs $a=0.15$ by **`-12.14%`** (`1.6699e-6` vs `1.9007e-6`, prose `-12.1%`).
  - Global 16-layer mean hMSE recomputed exact: `a=0.01` = `2.772277e-6` (strictly wins `16/16` vs `0.15` and `a*`, `<=` all policies `16/16`), `a=0.00` (with fallback jitter `0.01` on L0) = `2.796498e-6`, `a=0.15` = `3.054518e-6`, `a*` = `3.150885e-6` (`+3.16%` worse than `0.15`, raw paired `p=0.0401`, Holm `p=0.0802`). Layer 4 Frobenius MSE drops **`-41.30%`** (`2.2796e-5` vs `3.8835e-5` at `0.01`). **Honest Law-4 verdict (`FALSIFIED` global / `SUPPORTED` cliff) verified.**
- **Test A2 (`H2` & `H5` — live `ahrazzle/SiliGoedel-V3.2`, `8,192` Lean 4 tokens, `623` flips = `7.61%`):**
  - Inference-observable margin AUROC = **`0.921449`** (`0.9214`, DeLong 95% CI `[0.9137, 0.9292]`) vs Entropy AUROC `0.859694` (`0.8597`).
  - `TG-10%` flip recall = `58.11%` (`362/623`), **`+48.03 pp`** vs 5-seed Random-10% (`10.08%`, raw `p=2.424e-66`, Holm **`1.21e-65`**) and **`+21.03 pp`** vs Entropy-10% (`37.08%`, raw `p=1.375e-14`, Holm **`4.13e-14`**).
  - 64-token exact-match survival: `0.006331 -> 0.125905` = **`19.887×`** (`19.9×`, `0.63% -> 12.59%`). Other dense arms: `nvfp4_naive` `13.1×`, `nvfp4_fwht_uncentered` `14.3×`, `nvfp4_fwht_meancentered` `14.3×` — all exact.
  - Tier-1 FP16 `lm_head` fix rate of caught flips: **`31.77%`** (`115/362`, prose `31.8%`) at `10%` budget and **`60.0%`** (`24/40`) at `1%` budget.
  - `H5` false-safe blindspot (top 50% quantized margin `> 3.375`): **`3/623`** (`0.4815%`, Wilson 95% CI `[0.16%, 1.41%]`); **`0/2,460`** flips above `5.625` (deciles 7–9: `773 + 853 + 834 = 2,460`).
- **Test A3 (`H4` dense — `3,637,248` total blocks across 10 deciles, mean `363,725` per decile):**
  - Weight MSE: `nvfp4_naive = 1.799e-6`, `nvfp4_fwht_uncentered = 1.829e-6` (**`+1.67%`** Walsh-DC re-spike), `nvfp4_fwht_meancentered = 1.687e-6` (**`-6.23%`** vs naive; Decile 9 `363,766` blocks: **`-23.23%`** vs uncentered, **`-20.55%`** vs naive). End-to-end dense PPL `2.8987` vs `2.8711` naive (honestly marked `PARTIAL` dense).
- **Study 1A NVML Telemetry:** `155.056 W × 352.89 s / 3600 = 15.1995 Wh` (`EXACT`), `54,718.205 J / 3,153,920 tok = 0.017349 J/tok` (`EXACT`), `1 / 0.017349 = 57.6393 tok/J` (`EXACT`). Verbatim board-level disclaimer present.

### 3.2 Study 1B (`tubeguard_1b_qwen4_moe_receipt.json`, `H200`, `Qwen/Qwen4-35B-A3B`)
- **Routing Corpus:** `40` layers × `8,192` tokens = **`327,680`** routing events (`256` experts, top-`8`).
- **`H4` (MoE Strong Win):** `nvfp4_mcfwht_all` PPL `2.8842` vs `nvfp4_naive_all` `2.9224` and BF16 `2.8809` -> removes `(2.9224 - 2.8842) / (2.9224 - 2.8809) = 92.048%` (**`92.0%`**; NLL reduction `91.987%`) of BF16->NVFP4 PPL loss.
- **`H3` (Split Verdict — Partial):**
  - Norm-stratified L2 jump across all `9/9` strata (`perm_p = 0.0005`, Holm **`0.0025`**) verified on all 8 arms: pooled jumps `1.417×` (`int3_all`) and `1.70×–2.07×` across the other 7 arms; `3+` expert swap ratio reaches **`3.873×` (mean `0.7634/0.1971`) / `3.900×` (median `0.6865/0.1760`)** on `nvfp4_mcfwht_router_fp16` (`3.90×` exact).
  - Exact FP16 router (`router_fp16`) cuts churn by `13.95–18.69 pp`, leaving `54.54%–76.86%` of all routing events still flipping (`75.72%–80.74%` of the `_all` flips — see `m2`). Router AUROC `0.66–0.68` vs Entropy `0.45–0.52`; live 5% recomputation `70.19% -> 69.32%` vs `69.57%` Random-5%. Honestly graded `PARTIAL`.
- **`H2` & `H5` on MoE:** Output margin AUROC `0.9018–0.9450` (`EXACT`); `H5` false-safe rate triples at 3-bit (`int3_g64_all = 1.296%` -> `1.30%`, `int3_g64_router_fp16 = 1.34%`).
- **Study 1B NVML Telemetry:** `127.873 W × 617.35 s / 3600 = 21.9285 Wh` (`EXACT`), `78,942.648 J / 155,648 tok = 0.507187 J/tok` (`EXACT`), `1 / 0.507187 = 1.9717 tok/J` (`EXACT`). Verbatim board-level disclaimer present.

### 3.3 Independent Holm-Bonferroni, Zero-Leak Scoring & Offline 3-Mode Verification
- **Holm-Bonferroni Recomputation:** **`6/6` exact** on Study 1A (`a2_nvfp4_mc_tg10_vs_rand10 = 4.348027e-74`, `a2_siligoedel_tg10_vs_rand10 = 1.212183e-65`, `a2_nvfp4_naive_tg10_vs_rand10 = 3.395968e-63`, `a2_siligoedel_tg10_vs_ent10 = 4.126477e-14`, `a1_star_vs_015 = 8.019198e-02`, `a1_star_vs_perm = 1.994801e-01`) and **`6/6` exact** on Study 1B (`nvfp4_naive_rtg5_vs_rand5 = 5.132021e-45`, `4` stratified L2 jumps `= 2.498751e-03`, `int3_rtg5_vs_rand5 = 1.863916e-02`).
- **Zero BF16 Peeking:** Direct source inspection of `run_tubeguard_1a_siligoedel.py:667-675` and `run_tubeguard_1b_qwen4_moe.py:658-662, 709-721` confirms `TubeGuard` escalation scores use strictly quantized inference-time logit/router margins (`ref_margin_posthoc` is strictly a separately labeled diagnostic).
- **Offline 3-Mode Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `22.22 MiB` peak RSS, `0` `__pycache__`):**
  - `verify_wilkinson_tubeguard.py --receipts-dir receipts`: `RC = 0 / 0 / 0`, `0 B` stderr, `status = PASS` (`W1` `1/101`, `W2` `1313/529`, `W3` `1/10` / `-1/40`, `W4` `1/8` & `3/2003`, `W5` `0` vs `1/32` & `bent_uncertainty_product_sq = 1`, `W6` `margin = 2`, `H16_orthonormal_Q = true`, `sha256sums_verified = true`).
  - `test_mutations.py`: `RC = 0 / 0 / 0`, `0 B` stderr, **`MUTATION_SUITE_PASS: 10/10 mutants killed (100%)`**.
  - `brev_sm120_bench/golden_cpu_ref.py`: `RC = 0 / 0 / 0`, `0 B` stderr. `bash -n brev_sm120_bench/run_brev_sm120_bench.sh`: `RC = 0`.
- **AST & Public Hygiene (`16/16` staged files, `3,704 L` Python):** **`0` bare `assert`s**, **`0` secrets**, **`0` `/home/` or `/Users/` paths**, **`0` internal IDs** (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`), **`0` AI/vendor/CLI names**. Workflow sets `permissions: contents: read` and `persist-credentials: false`.

---

## 4. Merged Findings & Nits (`0 BLOCKER / 0 MAJOR / 4 MINOR / 5 NIT`)

| # | Severity | Source | Verified Location | Finding & Concrete Fix |
| :---: | :---: | :---: | :--- | :--- |
| **m1** | **MINOR** | Blinded (`F1`) + Mech | `siliquant/docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:115-120` & `transverse-interp/research_notes/wilkinson_tube_electrical_to_nn.md:115-120` vs `STUDY.md:36-42`, Part V, `PR_182_BODY.md`, `PR_16_BODY.md` | **Part III vs Part V `H4`/`H5` hypothesis renumbering collision (plus `H2` threshold drift):** Part III §2 (verbatim in both docs) defines `H4` = upstream-drift head-to-head, `H5` = NVFP4/FWHT, `H6` = sleep consolidation (and `H2` AUROC `>= 0.85` / kill `< 0.75`), whereas Part V, `STUDY.md:36-42`, and both PR bodies assign `H4` = `NVFP4` Block-16 `MC-FWHT` and `H5` = false-safe blindspot (and `STUDY.md:39` writes `H2` AUROC `>= 0.80`). All hypotheses clear both thresholds (`0.9214 >= 0.85`). **Fix:** Add an explicit 1-line renumbering footnote between Part III and Part V or harmonize `H4`/`H5` and the `H2` threshold across both docs. |
| **m2** | **MINOR** | Mech | `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:243`, `research_notes/wilkinson_tube_electrical_to_nn.md:163`, `PR_182_BODY.md:19`, `PR_16_BODY.md:13`, & `STUDY.md:40` vs `tubeguard_1b_qwen4_moe_receipt.json` | **`78%–81%` upstream-drift lower bound overstatement + `STUDY.md:40` events-vs-flips phrasing:** Exact `router_fp16 / all` flip-retention ratios across the 4 quantization schemes are `nvfp4_naive = 78.19%`, `nvfp4_mcfwht = 79.63%`, **`int4_g64 = 75.72%`** (`58.2791 / 76.9644`), `int3_g64 = 80.74%`. The true 4-scheme range is **`75.7%–80.7%`** (`int4_g64` sits `2.3 pp` below `78%`). Additionally, `STUDY.md:40` writes *"However, `54.5–76.9%` of flips persist from upstream $\delta h$ drift"*, conflating **% of all routing events** (`54.5%–76.9%`) with **% of flips** (`75.7%–80.7%`). **Fix:** Update `78%–81%` -> `75.7%–80.7%` (or `76%–81%`) and clarify `54.5%–76.9%` of all routing events (`75.7%–80.7%` of flips) in `STUDY.md:40`. |
| **m3** | **MINOR** | Mech | `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:222` vs `tubeguard_1a_siligoedel_receipt.json` | **`10×` self-contradictory block count in Test A3 prose:** Line 222 states *"Across all 64 layers (`3.64M` blocks per decile)"* and later in the same paragraph writes *"In the top `|μ_b|` decile (Decile 9, `363,766` blocks)"*. Raw receipt sum across all 10 deciles is `3,637,248` blocks **total** (`~363.7k` per decile). **Fix:** Change *"(`3.64M` blocks per decile)"* to *"(`3.64M` blocks total; `~364k` per decile)"*. |
| **m4** | **MINOR** | Mech | `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:202` (Table A1, row `a_ell*`) | **Inverted sign convention inside the same table row:** Row `a_ell*` prints Mean hMSE `3.1509e-06 (-3.16% vs 0.15)` (where `3.1509e-6` is **`+3.16%` higher/worse** than `3.0545e-6`, i.e., `-3.16%` relative improvement) directly beside Layer 0 Cliff hMSE `1.6699e-06 (-12.1% vs 0.15)` (where `1.6699e-6` is **`-12.14%` lower/better** than `1.9007e-6`). **Fix:** Write `3.1509e-06 (+3.16% higher / worse vs 0.15)` so `-` consistently denotes lower hMSE across columns. |
| **N1** | **NIT** | Blinded (`F2`) + Mech | `verify_wilkinson_tubeguard.py:1-15, 267-270, 398-407`, `STUDY.md:5` | **"Zero-float exact-Q" scope precision & internal key reuse:** All closed-form algebraic witnesses (`W1`–`W6`, `H16`) are genuinely exact `Fraction`/`math.isqrt`, but `verify_section3_and_5_tubeguard_and_h5:267-270` (`math.exp` at `L=512`) and `holm_bonferroni_adjust:398-407` use float64. Verifier checks `SHA256SUMS` + NVML schema rather than re-verifying empirical Holm/metric fields, and reuses label `W4` internally (`W4_minimax_a` vs `W4_rel_mse`). **Fix:** Scope docstring to *"exact-$\mathbb{Q}$ for all closed-form algebraic witnesses"*. |
| **N2** | **NIT** | Blinded (`F3`) + Mech | `golden_cpu_ref.py:45-60`, `verify_wilkinson_tubeguard.py:89`, `nvfp4_mcfwht_sm120.cu:35, 123-126, 256-265` | **E2M1 tie-breaking, E4M3 subnormal clamp, & bench NVML sampling:** Exact-$\mathbb{Q}$ verifier ties to smaller magnitude, `golden_cpu_ref.py` uses half-open thresholds (rounds half-way up), and CUDA uses `cvt.rn.satfinite.e2m1x2.f32` (RNE). In `nvfp4_mcfwht_sm120.cu:123-126`, clamping `raw_scale >= 1e-6f` underflows to `0.0` in `__nv_fp8_e4m3` (smallest subnormal `2^-9 = 0.001953125`), and `main():256-265` reads a single pre-benchmark NVML sample rather than integrated run power. **Fix:** Document tie-break convention and raise clamp to `>= 2^-9` when running live Blackwell benchmarks. |
| **N3** | **NIT** | Blinded (`F4`) | `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:4,135` & `research_notes/wilkinson_tube_electrical_to_nn.md:4,135` | **Sibling cross-references (`Foundation-0/continuum#61`, `studies/binary64-cliff-atlas/`, `A11`):** Blinded reviewer flagged these as internal jargon. Note `Foundation-0/continuum` is a public sibling org repo (not a secret/internal ID); optional polish to link full public URLs or keep as clean citations. |
| **N4** | **NIT** | Mech | `PR_182_BODY.md:17` vs `STUDY.md:38`, `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:188` | **Study 1A model attribution blur in PR body:** `PR_182_BODY.md:17` says *"On `ahrazzle/SiliGoedel-V3.2` (A100-SXM4-80GB, 3,153,920 tokens...), Layer 0 reaches $\kappa(H_0)=8.12\times 10^{20}$"*, whereas Test A1 ran on BF16 upstream `PrincetonPLI/Goedel-Prover-V3` (correctly distinguished in `STUDY.md` and `docs/`) and `3,153,920` is the aggregate Study 1A token count across both models. |
| **N5** | **NIT** | Mech | `STUDY.md:39` vs `docs/WILKINSON_TUBE_ELECTRICAL_TO_NN.md:214` & `tubeguard_1a_siligoedel_receipt.json` | **Holm-scope phrasing in `STUDY.md:39`:** Writes `TG-10% - Rand-10% = +56.65 to +59.83 pp (Holm p <= 3.40e-63)`, whereas `nvfp4_fwht_uncentered` (`+56.65 pp`, raw `p=5.08e-69`) is not inside the 6-test Holm dict (`docs/...md:214` accurately notes `raw`). |

---

## 5. Blinded Reviewer (`vibe` / `mistral-large-4-0`) Summary

- **Execution:** `27` `file_system.read_file` calls (`0` bash/write), `16/16` unique staged files read, `rc=0`, `95.2 s` wall (`91.03 s` internal span).
- **Verdict:** **`PASS_WITH_MINOR` (`0B / 0M / 1m / 3N`)** — independently re-derived exact-$\mathbb{Q}$ witnesses (`W1` `1/101`, `W2` `1313/529`, `2260226/13225`, `W5` `1/96` / DC `4`), independently verified both Study 1A and Study 1B NVML energy equations (`15.1995 Wh`, `0.017349 J/tok`, `57.6393 tok/J`; `21.9285 Wh`, `0.507187 J/tok`, `1.9717 tok/J`) and disclaimers, confirmed zero BF16 peeking in `run_tubeguard_1a_siligoedel.py`, confirmed non-vacuity of `10/10` mutations and `0` bare `assert`s, confirmed zero secrets/host paths/AI-vendor names, and flagged `F1` (`m1`), `F2` (`N1`), `F3` (`N2`), `F4` (`N3`).

---

## 6. Post-Audit Cleanup Confirmation

- Read-only staged snapshot `$HOME/.cache/aletheia-snaps/tubeguard_pr182_audit` unlocked (`chmod -R u+w`) and completely deleted (`SNAPSHOT_REMOVED_OK`).
- Parent directory `$HOME/.cache/aletheia-snaps` checked via `rmdir 2>/dev/null || true` (preserved unrelated sibling audit `silikernels_pr32_audit` untouched).
- Local target repositories untouched (`git -C $HOME/Projects/siliquant status --porcelain` empty; `git -C $HOME/Projects/transverse-interp status --porcelain` empty).
