# Brief: Sync Dec 24 Trackers & Claim Ledger (Focused, Fast)

Do ONLY tracker & claim ledger updates in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`. Do NOT touch `publish/aletheia-corpus/`, `scratch/sprint_dec24/crystalline_context_s1/`, or `hermitian_weft_s1/`.

## 1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md`
Inspect top/relevant section first, then record verified live balances as of `2026-12-24 18:29Z`:
- **Hugging Face (`ahrazzle`):** `~$7.46` remaining (`$7.50` confirmed by PI minus `$0.0416` for Track B L40S job `6b2d62f31ba84414f28f9992`; Track C L40S cap `<= $1.20` currently running; stale `$121.16` superseded; HALO Space `ahrazzle/Halo-OrthTriad-Writeup-mlabs` backed up locally & deleted).
- **Modal (`ahraz-arifuddin`, CLI `v1.7.0` verified live):** **`$35.00`** fresh credits secured (`$0` spent).
- **Nebius Token Factory:** **`$87.00`** fresh credits secured (`$0` spent).
- **Combined active cloud compute war chest:** **`~$129.46`**.

## 2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` & `PI_IDEAS_LEDGER.md`
Append concise status updates (matching existing schema/format) for:
- `LPI-325e`: GPU V5 real 28-layer/196-matrix `Qwen2.5-1.5B` (`3.034x`/`9.78x` EDP at B=1, `3.526x` fused SwiGLU, `600/600` Holm `p=0.009983`, Layer-26 Cholesky+W4 rescue `10,562 -> 84.55` PPL, overall `FAIL` on B=2 PMU phase-lock/free KL/wall sync, peeled via SOP-27 `f6b063bac24b`).
- `LPI-328a`: `SchurDiff-0.5B-Coder` `STAGE1_FAIL` -> SOP-27 `HARD_KILL` at `$0` cloud spend (T1 `MASK==EOS==151643` + T4 bedrock `< +2 pp` serial headroom; `0f2d671b1547`).
- `LPI-328b`: `Crystalline-Context-1.5B` local `0x48` (`88C` orphan zombie fixed) -> HF Jobs `l40sx1` (`6b2d62f31ba84414f28f9992`, `83.3 s`, `$0.0416`, `0` NVML/Xid faults, `59/59` R4 faults) -> `STAGE1_FAIL (KILL_QUALITY)` (`Full W4 17.79` vs `B 29.69` vs `memoryless 29.75` `353/247` `Holm-6 p=5.19e-5` vs `swapped_fit 29.69` `295/305` `Holm-6 p=1.0`; SOP-27 Why-Peel active).
- `LPI-328c`: `Hermitian-Weft-151M` (`37.9M` pilot) CPU prep PASS (`14/14` faults) -> running on HF Jobs `l40sx1` (`<= $1.20` cap).
- Shipped PR/comments: `Moissanite-Labs/diffusion#10` (`ee165780e4e4`), `mpai17/ankhdjet#1#issuecomment-8040790100`.

## 3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`
Update `LPI-325e` (CLOSED/PEELED), `LPI-328a` (CLOSED/HARD_KILL), `LPI-328b` (STAGE1_FAIL/WHY_PEEL), `LPI-328c` (RUNNING_L40S_S1), keeping strictly **`<= 25` open WIP rows**!

## 4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/claim_ledger.sqlite`
Inspect existing schema and rows first (do NOT modify or delete existing rows!), then insert accurate rows for `LPI-325e`, `LPI-328a` (`HARD_KILL`), and `LPI-328b` (`STAGE1_FAIL`).

## Output
Write a concise `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_DEC24_TRACKERS_SYNC.md` with exact updated counts (`EXPERIMENTATION_QUEUE.md` open WIP count, `PI_INBOX.jsonl` line count, `claim_ledger.sqlite` status counts, `COMPUTE_CREDITS.md` balances).
