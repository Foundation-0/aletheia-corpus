# EXP-LPI61A — SilInkling-3.0 Ancestry-First Compounding (`NO-GO`, Fail-Closed)
- **Verdict:** **`NO-GO`** (`hf_publish_action = HELD_FAIL_CLOSED`; `ahrazzle/SilInkling-3.0` NOT published to HF Hub; `WEIGHTS=0` in `expedition/` & `siliquant/`).
- **Ancestry:** Direct BF16 edit on `ahrazzle/SilInkling-2-Mini-FormA@5c3f5a3cbc` (`1,166` DLs; sibling `ahrazzle/SilInkling-2.0@72792978f5`, `283` DLs) — `48` BF16 loop-controller `down_proj` tensors (`14.16M` params, `layers 6..17`), `0` MoE router diff, `0` expert re-quantisation.
- **Locked Hashes:** Preregistration `40167d01368e842eb993270e4b50f7fb4ddb458c8d55d76e1ef18330828ae869`; candidate delta (HF bucket only, unshipped) `46dbca20b828bbaa55b3f5066901951b46d5e5e3f8db65e10562b5b58f4a51cc`.
- **PR & CI:** `https://github.com/Moissanite-Labs/siliquant/pull/177` (commit `2a8a58b6a0d366993287b0462351a6bdb37d2cea`, **12/12 CI GREEN**, `check.sh` 3-mode R4 parity + `7/7` mutants killed, `aletheia audit-check --safety-scan PASS`).
- **Total GPU Spend:** **`$5.444` <= `$5.75` cap** (`a100-large`: J1 `$2.415`, J2 `$0.384`, J3 `$1.251`, J4A `$0.290`, J4B `$0.537`, J4C `$0.567`; `0` active jobs).

| Arm / Stage | WT2 KLD | DreamRed | AdvAmp Delta | trap8@256 | 20p@2048 Acc | Stalls / Cutoffs | Clean FPR | Tokens | Gate |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `v2_baseline` (`FormA`) | `0.000000` | `0.000%` | `0.00%` | `2/8` | **`20/20`** (`4/4,16/16`) | `0/20` / `0` | `0/4` | `14,001` | Parent |
| `null_rand_rem_orth` (`0.75`) | `0.001370` | `+0.177%` | `-2.79%` | `3/8` | — | — | — | — | Stage 1 null |
| `null_rand_raw` (`0.75`) | `0.002640` | `-0.385%` | `-3.90%` | `2/8` | — | — | — | — | `concise 8/12` |
| `v2_schmitt_pac` (`th=0.50`) | `0.000000` | — | — | — | `18/20` (`4/4,14/16`) | `0/20` / `2` (`p04,p12`) | `0/4` | `12,076` | **FAIL (-10pp)** |
| `v2_loop_rem` (`eps=0.75`) | `0.001540` | `+1.727%` (`9.76x`) | `-14.65%` (`5.25x`) | `3/8` | `19/20` (`4/4,15/16`) | `1/20` (`p12`) / `0` | `0/4` | `15,072` | **FAIL (-5pp)** |

- **Root Cause (Law 4 Falsification):** Stage 1 short-horizon gains (`DreamRed 9.76x` null, `AdvAmp 5.25x` null, `WT2 KLD=0.001540`) did NOT transfer to `2048`-token reasoning: `loop-REM` raised `dream_core_p3_over_p1` (`0.8064->0.8463`), stretching `p02` (`375->1049`), `p16` (`1617->2042`), and stalling `p12` (`1608->2048`, wrong `12` vs `30`; `+7.65%` tokens).
- **Schmitt-PAC Insight:** Default-on `th=0.50` over-triggered on slow-converging traps (`p04@538`, `p12@798` vs `20/20` `0`-stall parent), whereas shadow monitoring on `v2_loop_rem` hit **`1/1` stall precision & `1/1` recall** (`shadow_latched=['p12']`, `0/4` clean FPR, `0` dwell viol., `-85.71%`/`-97.67%` chatter vs `single_high`/`single_mid`) -> confirmed strictly as opt-in guard.
- **Local Receipts:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/silinkling3_work/receipts/` (`stage0`, `stage1`, `stage2` x3).
