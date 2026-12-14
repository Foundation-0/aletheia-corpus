# EXP-LPI61A — `SilInkling-3.0` Compound Build Findings (2026-12-13 / 14)

- **Status:** `BLOCKED_ON_BUDGET_CAP` (`$4.34 / $4.50` spent; `$0.16` left; **NO HF PUBLISH** — fail-closed gate held).
- **Parent Lineage:** `ahrazzle/SilInkling-2-Mini-FormA@5c3f5a3cbc` (`1,166` DLs) + sibling `SilInkling-2.0@72792978f5` (`283` DLs).
- **Conservation:** `0` diff on all `24` MoE routers (`8413cbd0a19b9a46`) & `3,072` packed `A_16 Block-H4` experts (`d8e78f259a009d74`); `WEIGHTS=0` in `expedition/`.
- **Preregistration (LOCKED):** `SHA-256=40167d01368e842eb993270e4b50f7fb4ddb458c8d55d76e1ef18330828ae869`; local R4 (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare asserts, `6/6` mutants killed.
- **Stage 0/1 (SEALED, `loop-REM` strictly on `48` BF16 `down_proj` tensors = `14.16M` params):**
  - `v2_baseline`: `WT2 PPL=8.0434`, `DreamAmp=6.2865`, `AdvAmp=3.6958`, `concise_12=9/12`, `trap8@256=2/8`.
  - `loop-REM eps*=0.75`: `WT2 PPL=8.0488`, **`WT2 KLD=0.001540`**, `Concise KLD=0.011911`, **`DreamRed=+1.727%`** (`9.76x` vs H-orth null `+0.177%`), **`AdvAmp=3.1544 (-14.65%)`** (`5.25x` vs H-orth null `-2.79%`), `concise_12=9/12`, **`trap8@256=3/8` (+50% rel.)**.
  - `null_rand_rem_orth (0.75)`: `WT2 KLD=0.001370`, `DreamRed=+0.177%`, `AdvAmp=3.5927 (-2.79%)`, `concise_12=9/12`, `trap8@256=3/8`; `null_rand_raw (0.75)`: `WT2 KLD=0.002640`, `DreamRed=-0.385%`, `concise_12=8/12`, `trap8@256=2/8`.
  - Candidate 48-tensor delta sealed in bucket (`28.32 MB`, `SHA-256=46dbca20b828bbaa55b3f5066901951b46d5e5e3f8db65e10562b5b58f4a51cc`, `cal_leak_delta=3.00e-8`).
- **Stage 2 Arms 1–2 (SEALED, 20p @ `2048` tok, resident BF16 parity `KL=-1e-8`, `10 Hz` NVML):**
  - `v2_baseline`: **`20/20`** (`4/4` clean, `16/16` trap), `0/20` stalls, `14,001` tok (`19.53 tok/s`, `233.6 W`, `53.3 GiB` VRAM); replay chatter `-50.0%` vs single-high / `-96.55%` vs single-mid, `0` dwell viol., `0/4` FPR.
  - `v2_schmitt_pac` (default-ON `theta_high=0.50`): **`18/20 (-10 pp REGRESSION)`**, `4/4` clean (`0/4` FPR), `0/20` stalls, `12,076` tok (`-13.75%`), 2 premature cutoffs (`p04` `peak_haz=0.5077`, `p12` `peak_haz=0.5126`).
- **Why Blocked & Spend Breakdown (`$4.34` total, 0 active jobs):** Job1 `$2.415` (`57.95m`) + Job2 `$0.384` (`9.22m`) + Job3 `$1.251` (`30.02m`) + Job4A `$0.290` (`6.97m`, canceled early after seeing eager Python 128-expert loop CPU dispatch floor `798 ms/step` at `B=17..20`).
- **Missing to Release:** Arm 3 (`v2_loop_rem`, 20p) + Stage 3 cold subprocess reload (`l4x1`, `$0.033`).
- **Resumable Artifacts:** `hf://buckets/ahrazzle/jobs-artifacts/silinkling3_{src,receipts}/` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/silinkling3_work/`.
- **Decision Needed:** (A) Approve `+$0.65` (`$5.00` cap) to finish Arm 3 + cold reload & ship `ahrazzle/SilInkling-3.0` (iff `20/20` + cold `PASS`) + `siliquant` PR; OR (B) freeze spend at `$4.34`, hold HF publish, and open add-only `siliquant` PR with all verified Stage 0/1/2a/2b findings.
