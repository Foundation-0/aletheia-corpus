# Blinded European Independent Read-Only Audit: `VIBE-E41` (`Moissanite-Labs/silikernels#32`)

- **Audit ID:** `VIBE-E41` (`VIBE-E41-SILIKERNELS-PR32-DEC14`)
- **Date (UTC):** `2026-12-14 11:30Z`
- **Target PR:** [`Moissanite-Labs/silikernels#32`](https://github.com/Moissanite-Labs/silikernels/pull/32) (`feat/sm120-nvfp4-fwht-sass`)
  - **PR Head Commit:** `9830b8a2cdb5669c6b8f1e77d45c8defed5cf5bf`
  - **Base Branch (`main`):** `1ec2494c6adc649b8a21863c84d90daa23e47691`
  - **Diff Footprint:** `32` added files (`+29,432 / -0` lines, `0` deletions) + fetched PR body (`PR_32_BODY.md`) = `33` staged files (`29,452` lines, `1,568,825 B`)
  - **Live GitHub CI Status:** `25 / 25` checks **GREEN** (`0` failing, `0` pending, `0` skipped; `mergeable=MERGEABLE`, `isDraft=False`)
- **Blinded Reviewer:** `vibe 3.2.1` / `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) launched via plugin `scripts/ext_worker_run.py`
  - **Blinding Integrity:** `0` model/vendor/tier/CLI names, `0` internal IDs (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`), `0` personal filesystem paths in blinded prompt (`8,508 B`, `sha256:3b81af1693d95e5a76a314e7e49021fb7871682eb2379ff79c4e2e6e802a9b95`)
  - **Tool Telemetry:** `rc=0`, elapsed `147.6 s`, `39 / 39` `file_system.read_file` calls (`0` failed, `0` shell/write/other tools), **`33 / 33` (100%) unique staged files read**
  - **Raw Log:** `scratch/VIBE_E41_SILIKERNELS_PR32.log` (`676,500 B`, `sha256:94e395792b6ecf3e7a4915799620869c667d57dc2d5ad14d960fabe2a261e611`)
- **Resource & Isolation Envelope (`SOP-11` / `K-06`):**
  - `$0` cloud spend, `0` local GPU usage (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`), `0` local `lake build`
  - Peak local child RSS during 3-mode Python parity + mutation suite + standalone C11 oracle compile/run: **`49.27 MiB`** (`< 50 MiB` budget)
  - Isolated staging snapshot (`$HOME/.cache/aletheia-snaps/silikernels_pr32_audit/`) verified `0` git-blob-SHA mismatches vs GitHub API & `git ls-tree`, locked `chmod -R a-w` for the blinded reviewer, and **purged post-verdict** (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`, target repo `silikernels` `0` dirty lines)

---

## 1. Verdict & Severity Summary

| Track | Verdict | BLOCKER (`B`) | MAJOR (`M`) | MINOR (`m`) | NIT (`N`) | Merge Readiness |
|---|---|:---:|:---:|:---:|:---:|---|
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`)** | **`PASS_WITH_NITS`** | `0` | `0` | `0` | `2` | Safe to merge |
| **Combined Adjudicated (`VIBE-E41` = Blinded + Independent Source/Mechanical)** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`2`** | **`5`** | **Safe to merge** (`0` blockers/majors; all headline metrics & receipts exact) |

Every headline hardware, SASS, `ncu`, NVML, accuracy/obstruction, 12,000-case compiler-differential, C11-oracle, cryptographic (`20/20 SHA256SUMS`), mutation (`7/7`), and public-hygiene claim in PR #32 holds without a single numerical contradiction. The two adjudicated `MINOR` items are (1) a broken relative path to `cpu_exact_oracle.c` inside the GPU replay shell driver `cuda/run_all.sh:78` (does not affect the offline verifier or CI), and (2) an overstated per-lane DC order of magnitude in prose (`10^8` in `README.md:94` vs exact `C = 2^23 + 16*(c mod 512) ≈ 8.39×10^6` in both C11 and CUDA sources, where `16*C ≈ 1.34×10^8` is the 16-element sum).

---

## 2. Adjudicated Findings Table (Deduplicated, Line-Verified)

| ID | Severity | Source | Location | Verified Evidence | Recommended Action |
|---|---|---|---|---|---|
| **m1** | **MINOR** | Independent source audit | `studies/sm120-nvfp4-fwht-sass/cuda/run_all.sh:78` | `run_all.sh:78` runs `gcc ... "${STAGE_DIR}/cpu_exact_oracle.c"`, where `STAGE_DIR` resolves to `studies/sm120-nvfp4-fwht-sass/cuda`. In the committed layout the oracle lives at `studies/sm120-nvfp4-fwht-sass/oracle/cpu_exact_oracle.c`. Invoking `bash studies/sm120-nvfp4-fwht-sass/cuda/run_all.sh` per `README.md:150` fails immediately under `set -euo pipefail`. *(Offline `verify_sm120_study.py:353` resolves `study_dir / "oracle" / "cpu_exact_oracle.c"` correctly.)* | Change `${STAGE_DIR}/cpu_exact_oracle.c` to `${STAGE_DIR}/../oracle/cpu_exact_oracle.c` in a follow-up patch or pre-merge polish. |
| **m2** | **MINOR** | Independent source audit | `studies/sm120-nvfp4-fwht-sass/README.md:94` | Table row `fwht16_uncentered` describes input as `DC 10^8 + ±1 Walsh probe`, whereas both `oracle/cpu_exact_oracle.c:113` and `cuda/sass_fma_cliff_hunter.cu:530` set per-lane DC `C = (1LL << 23) + (c % 512) * 16` (`[8,388,608, 8,396,784] ≈ 8.39×10^6`). That value is deliberately chosen so FP32 `ULP(C)=1.0` keeps `C ± 1` exact while `2C >= 2^24` crosses `ULP=2.0` (`16C ≈ 1.34×10^8` is the 16-lane sum, not per-lane DC; at per-lane `10^8`, FP32 `ULP=8.0` would erase `±1` prior to the butterfly). | Update prose to `DC ~8.39×10^6 (2^23 + 16k) + ±1 Walsh probe` (or note `16C ≈ 1.34×10^8` sum). |
| **N1** | **NIT** | **Both** (Blinded `N1` + Independent) | `studies/sm120-nvfp4-fwht-sass/README.md:17` *(blinded cited L16)* | States `k_verify_hw_fp4_fp8_codecs` verified hardware FP4/FP8 SASS with **"0 / 16 FP4 mismatches and 0 FP8 mismatches"**. This conflates the 16-point standalone grid probe (`cuda/probe_sm120_fp4_mma.cu:41-64`) with `k_verify_hw_fp4_fp8_codecs` (`cuda/nvfp4_fwht_bench.cu:1046-1062`), which checks `4,128` FP4 inputs (`2,064` pairs: 32 grid + 4,096 random) and `4,096` FP8 inputs (also checking FP4 unpacked value equality ignoring `-0.0/+0.0` sign bit vs exact byte equality for FP8). | Rephrase to `"0 mismatches across all 4,128 FP4 and 4,096 FP8 test vectors (plus 0 / 16 in the standalone grid probe)"`. |
| **N2** | **NIT** | **Blinded `N2`** (verified exact lines) | `studies/sm120-nvfp4-fwht-sass/verify/verify_sm120_study.py:224-228, 336-338` *(blinded cited L232-247)* | Verifier pins exact `SHFL_ops` (`3/9/12/9/13`) and Study B FP-opcode counts (`FMUL/FADD/FFMA/DMUL/DADD/DFMA/MUFU`), while quantiser `total_instructions` (`128/151/165/156/171`) are unchecked and `energy_tax_pct` uses coarse threshold inequalities (`< 1.0`, `fused < pre`, `< 6.0`). Receipt integrity remains cryptographically locked via `SHA256SUMS`. | Optional: pin exact `total_instructions` and tight tolerance bounds around headline `energy_tax_pct`. |
| **N3** | **NIT** | Independent source audit | `PR_32_BODY.md:12` | States that on `multi_outlier_llm_real`, *"uncentred `FWHT_16` worsens every metric"*. In `accuracy_results.json`, `argmax_flips` changes marginally from `717` to `715` (`17.50% -> 17.46%`; inside-tube unchanged `470/1042`, outside `247 -> 245`), while $\Phi_{16}$ (`2.480 -> 3.040`), recon rel-$L_2$ (`0.1292 -> 0.1743`), and logit rel-$L_2$ (`0.1323 -> 0.1699`) all degrade sharply. `README.md:69` does not overstate this. | Tighten PR description wording to `"worsens Φ_16, reconstruction, and logit error"` (leaving `README.md` untouched). |
| **N4** | **NIT** | Independent source audit | `studies/sm120-nvfp4-fwht-sass/README.md:39` | Refers to standalone NVFP4 WMMA GEMMs as *"unpack-to-FP16 WMMA reference"* and attributes the 1.53×–2.07× slowdown to adding $B\mu_x\mu_w$ *"inside the software WMMA inner loop"*. In `cuda/nvfp4_fwht_bench.cu:556-672`, `k_nvfp4_gemm_wmma_plain` and `k_nvfp4_gemm_wmma_mc` unpack to **`__nv_bfloat16` (`BF16`)** WMMA fragments (not FP16), and the rank-1 mean correction (`L659-672`) runs in a per-tile **epilogue after** the `kb` WMMA loop (still inside the same kernel). | Clarify `"unpack-to-BF16 WMMA reference"` and `"per-tile epilogue inside the WMMA kernel"`. |
| **N5** | **NIT** | Independent source audit | `studies/sm120-nvfp4-fwht-sass/cuda/nvfp4_fwht_bench.cu:1468`; `verify/test_sm120_study_r5.py:42` | `nvfp4_fwht_bench.cu:1468` comment says `excess kurtosis` whereas `L1484` computes raw Pearson kurtosis `m4 / m2^2` (`~3.00` for Gaussian; `README.md` accurately prints `Kurtosis`). Also `test_sm120_study_r5.py` uses `shutil.copytree` without relaxing read-only permissions, causing `PermissionError` if run directly against a `chmod -R a-w` tree (non-issue on standard writable checkouts). | Optional comment/chmod cleanup. |

---

## 3. Verification Matrix — Exact Cross-Checks

### 3.1 Study A: Blackwell `sm_120a` `ncu`, SASS, Energy & Accuracy Receipts
- **Cryptographic Integrity:** `sha256sum -c SHA256SUMS` over `studies/sm120-nvfp4-fwht-sass/receipts/`: **`20 / 20 OK`** (`RC=0`).
- **Raw `ncu` CSV vs Parsed JSON:** `3,421 / 3,421` metric cells across all `11` profiled kernels in `ncu_raw.csv` match `ncu_summary.json` with **`0` discrepancies**.
- **Spills & Shared Memory (`ncu` + `ptxas_summary.txt`):**
  - All `11 / 11` `ncu`-profiled kernels report `l1tex__t_sectors_pipe_lsu_mem_local_op_ld.sum == 0` and `st.sum == 0` (`LDL=0, STL=0`).
  - `ptxas_summary.txt` confirms `0` non-zero spill lines across every compiled entry function (`0 bytes spill stores, 0 bytes spill loads`; all 5 quantisers `17–18` regs, `0 B` SMEM, `0` stack; GEMMs `44–48` regs; Study B `k_fwht16_lowprec` uses `256 B` local stack array with `0` register spills).
- **Quantiser Hardware Table (Exact Cell-for-Cell Match across `README.md`, `ncu_raw.csv`, `sass_summary.json`, `bench_results.json`, `energy_per_kernel.json`):**
  - `quant_plain`: `17` regs, `0 B` SMEM, `128` SASS insts, `3` `SHFL`, `85.00%` warps, `93.39%` DRAM SOL, `32.32%` L2, `165.0328 W` (`n=25`), `0.00%` tax.
  - `quant_fwht16_uncentered`: `17` regs, `0 B` SMEM, `151` SASS insts, `9` `SHFL`, `84.88%` warps, `93.34%` DRAM SOL, `32.16%` L2, `165.0616 W` (`n=25`), `+0.24%` time / `+0.26%` (`+0.2596%`) energy tax.
  - `quant_fwht16_mc_pre`: `18` regs, `0 B` SMEM, `165` SASS insts, `12` `SHFL`, `83.50%` warps, `92.69%` DRAM SOL, `31.48%` L2, `165.0196 W` (`n=24`), `+7.16%` time / `+7.15%` (`+7.1520%`) energy tax.
  - `quant_fwht16_mc_fused`: `17` regs, `0 B` SMEM, `156` SASS insts, `9` `SHFL` (`0` extra shuffles), `84.12%` warps, `93.07%` DRAM SOL, `31.76%` L2, `165.0252 W` (`n=25`), `+5.99%` time / `+6.03%` (`+6.0288%`) energy tax.
  - `quant_fwht64_mc_fused`: `18` regs, `0 B` SMEM, `171` SASS insts, `13` `SHFL`, `84.56%` warps, `93.19%` DRAM SOL, `31.94%` L2, `164.9672 W` (`n=25`), `+4.81%` time / `+4.83%` (`+4.8327%`) energy tax.
- **NVML Raw CSV Trapezoidal Re-Integration (`nvml_power_10hz.csv` via `mono_s`):**
  - `553` samples, `dur = 55.199992 s`, `sampling_hz_actual = 10.000001 Hz`, `avg = 137.072826 W`, `min = 19.0000 W`, `peak = 168.7610 W`, `avg_clk = 2016.5660 MHz`, `max_temp = 63.0 C`, `trap_J = 7576.771939 J`, `energy_wh_run = 2.10465887 Wh` — **bit-for-bit exact match** to `nvml_summary.json`.
  - Mandatory board-level NVML energy disclaimer present verbatim in `PR_32_BODY.md:18`, `README.md:128`, `nvml_summary.json`, and `energy_per_kernel.json`.
- **Accuracy & Honest Logarithmic-Grid Obstruction (`accuracy_results.json`):**
  - All `7` distributions verified exact: `multi_outlier_llm_real` (`Φ_16: 2.480 -> 1.802`, logit rel-$L_2$ `0.1323 -> 0.1176` `-11.1%`, argmax flips `717 -> 657` `-8.4%`); honest 1-sparse `attention_sink_spike` obstruction (`Φ_16: 3.967 -> 1.262`, yet plain NVFP4 recon rel-$L_2$ `0.0922` beats MC-FWHT16 `0.1134`, argmax flips `734` vs `861`, H64 p99 `2.827`); BF16 outside-$T_{\mathrm{RMS}}$ flips `= 0` across all 7 distributions.

### 3.2 Study B: 12,000-Case Compiler SASS/FMA Differential Audit
- **CPU vs GPU Strict Parity:** **`0 / 12,000`** sign disagreements between standalone C11 `-O2 -std=c11 -ffp-contract=off` (`cpu_exact_oracle.c`) and `nvcc -O0 -fmad=false` (`diff_strict_nofma.json`).
- **Compiler Contraction Divergences (`diff_default_fma.json`, `diff_fastmath.json`, `diff_pairwise_matrix.json`, `diff_lowprec.json`):**
  - `-O3 -fmad=true` vs strict: **`4,435`** total divergences (`659` sign flips; total sign flips vs exact `__int128` jump `1,067 -> 2,760`).
  - `schur_fp32`: **`766 / 2,000`** sign flips, `923` zeros, **`1,805 / 2,000` (`90.25%`)** antisymmetry violations (`FMUL+FFMA`).
  - `schur_fp64`: **`637 / 2,000`** sign flips, `861` zeros, **`1,725 / 2,000` (`86.25%`)** antisymmetry violations (`DMUL+DFMA`).
  - `dot_margin_fp32`: **`188 -> 687`** (`562` flips + `125` zeros = `3.65×` amplification under `32 FFMA`).
  - `orbital_fp32` under `--use_fast_math`: `99 -> 33` SASS insts, single unrefined `MUFU.RCP` + `FFMA.FTZ`, **`194`** sign divergences vs default (`244` flips vs exact).
  - `fwht16_mc` vs `fwht16_uncentered`: **`0 / 3,000`** errors across FP32/FP16/BF16/NVFP4 after block mean subtraction vs `1,400` FP32 zeros and `3,000 / 3,000 / 2,937` (`68` flips) in FP16/BF16/NVFP4 uncentred.
  - Verbatim `sm_120a` SASS witnesses (`sass_witnesses.txt` & `sass_summary.json`) confirmed for `DMUL+DADD` vs `DMUL+DFMA`, `MUFU.RCP`, `FFMA.FTZ`, and integer/hex witness bit patterns.

### 3.3 Offline 3-Mode Python Parity, Mutation Kills, C11 Oracle & Public Hygiene
- **`verify_sm120_study.py --json` (`-I -B`, `-I -O -B`, `-I -B -W error`):** `rcs=[0, 0, 0]`, **byte-identical** (`578 B` stdout, `0 B` stderr, `sha256:3189b3402d4b4369`).
- **`verify_sm120_study.py` (`-I -B`, `-I -O -B`, `-I -B -W error`):** `rcs=[0, 0, 0]`, **byte-identical** (`SM120_STUDY_VERIFY_PASS=1 files=20 ncu=11 oracle_cases=12000`, `0 B` stderr, `sha256:2d2f643c4cc0497a`).
- **`test_sm120_study_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`):** `rcs=[0, 0, 0]`, **byte-identical** (`SM120_STUDY_R5_PASS=1 mutations_rejected=7`, `0 B` stderr, `sha256:58b9e1046cb7d3b8`, **`7 / 7` mutation kills**).
- **Standalone C11 Oracle (`gcc -O2 -std=c11 -ffp-contract=off -Wall -Wextra -Werror`):** `gcc_rc=0` (`0 B` stderr), `run_rc=0`, `CPU_ORACLE_PASS=1 total=12000` (`mism=6140`, `flips=1067`, exact match to `diff_pairwise_matrix.json`).
- **Peak Child RSS & Bytecode:** `49.27 MiB`, `PYCACHE_ARTIFACTS=0`.
- **AST & Public-Repo Hygiene (all 33 staged files):** `0` bare `assert`s across all 4 Python files (`verify_sm120_study.py`, `test_sm120_study_r5.py`, `nvml_power_logger.py`, `parse_ncu_sass.py`), `0` duplicate JSON keys across 11 JSON files, `0` symlinks, `0` CRLF, `0` weights, `0` secrets, `0` personal `/home/<user>` or `/Users/<user>` paths (sanitized `<remote_gpu_host>`/`<remote_workdir>` placeholders only), `0` internal IDs, `0` AI/vendor names, `0` TODO/draft markers. CI workflow pins action commit SHAs, sets `persist-credentials: false`, and scopes `permissions: contents: read`.

---

## 4. Complete 33-File Staged Manifest & Blinded Coverage (`33 / 33` Read)

| File | Lines | Bytes | Git Blob SHA-1 (12) | SHA-256 (12) | Read by Blinded Reviewer |
|---|---:|---:|---|---|:-:|
| `.github/workflows/verify-sm120-nvfp4-fwht-sass.yml` | 86 | 3,916 | `ddac37349f5e` | `266dddaf5e9f` | YES |
| `PR_32_BODY.md` | 20 | 3,946 | `8be534492d11` | `fb63e3e71753` | YES |
| `studies/sm120-nvfp4-fwht-sass/README.md` | 150 | 18,622 | `23f713844719` | `358618fe68ab` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/nvfp4_fwht_bench.cu` | 1,618 | 75,370 | `73efcee8c728` | `38ce317a6af7` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/nvml_power_logger.py` | 229 | 8,390 | `afa627440fb2` | `ed4dcf777a8d` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/parse_ncu_sass.py` | 346 | 13,127 | `a3bebb90cff5` | `f08433089802` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/probe_sm120_fp4_mma.cu` | 76 | 2,567 | `b1f1b3134b42` | `4ecab936f642` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/run_all.sh` | 149 | 7,831 | `c2d701376579` | `7b947b93ce97` | YES |
| `studies/sm120-nvfp4-fwht-sass/cuda/sass_fma_cliff_hunter.cu` | 919 | 43,299 | `8826b817a3c3` | `0d817372a8dc` | YES |
| `studies/sm120-nvfp4-fwht-sass/oracle/cpu_exact_oracle.c` | 172 | 7,370 | `69c417ccfbd2` | `98d4b27a120a` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/SHA256SUMS` | 20 | 1,704 | `27b0b1292d67` | `dbc4e1a4a7f3` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/accuracy_results.json` | 178 | 25,540 | `6689c81c4b15` | `a8b5c04b7f39` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/arch_selected.txt` | 1 | 22 | `1327b3eaeb95` | `0b8c20d77b4b` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/bench_results.json` | 21 | 1,556 | `0129b75d84a5` | `14de1a604ec4` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/diff_default_fma.json` | 13 | 1,676 | `c05c7489d5ea` | `61a4ce8fd68a` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/diff_fastmath.json` | 13 | 1,673 | `24bd416d26a0` | `a9a8b46174de` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/diff_lowprec.json` | 25 | 3,590 | `587882c44a4e` | `561042d7b972` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/diff_pairwise_matrix.json` | 298 | 7,105 | `fd58de9b7c4e` | `687e39a5a4ac` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/diff_strict_nofma.json` | 13 | 1,636 | `cc9cd0cb1900` | `6907df36d8d9` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/energy_per_kernel.json` | 113 | 3,663 | `ad192e145f3e` | `61f32790cdac` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/hardware_toolchain.txt` | 49 | 3,080 | `9a2c1ba66f42` | `1d3689f0f57d` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/ncu_details.csv` | 607 | 177,518 | `99cfc2454287` | `64aaa59a043d` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/ncu_raw.csv` | 16 | 37,695 | `7d3c899dbf9a` | `0ad67150d5fe` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/ncu_status.txt` | 2 | 58 | `ee8184446834` | `0c413760d195` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/ncu_summary.json` | 16,154 | 434,230 | `d1a354696a4c` | `02b6d925cb45` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/nvml_power_10hz.csv` | 554 | 38,932 | `274acc663348` | `480664b1da79` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/nvml_summary.json` | 393 | 11,617 | `9a32dde7ee35` | `66305178892d` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/probe_fp4_run.txt` | 1 | 58 | `3ad84f410c64` | `1789109f6bee` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/ptxas_summary.txt` | 214 | 13,589 | `3101a274f1c9` | `e939a947ca0c` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/sass_summary.json` | 2,962 | 207,963 | `88027804e21c` | `457c536a9f21` | YES |
| `studies/sm120-nvfp4-fwht-sass/receipts/sass_witnesses.txt` | 3,397 | 379,462 | `8508c70fc166` | `c23080d6f019` | YES |
| `studies/sm120-nvfp4-fwht-sass/verify/test_sm120_study_r5.py` | 136 | 5,435 | `cee14ff08c32` | `0c820e10e1e7` | YES |
| `studies/sm120-nvfp4-fwht-sass/verify/verify_sm120_study.py` | 507 | 26,585 | `496a31bae9fa` | `84a203aaf0c5` | YES |

---

## 5. Post-Audit Cleanup Confirmation

- Executed: `chmod -R u+w "${HOME:?}/.cache/aletheia-snaps/silikernels_pr32_audit" && rm -rf "${HOME:?}/.cache/aletheia-snaps/silikernels_pr32_audit" && rmdir "${HOME:?}/.cache/aletheia-snaps" 2>/dev/null || true`
- Verified: `SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`, local `silikernels` checkout untouched (`SILIKERNELS_DIRTY_LINES=0`).
