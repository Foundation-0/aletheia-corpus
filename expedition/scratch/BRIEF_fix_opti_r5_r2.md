# Worker Brief: `fix-opti-r5-r2` (Surgical 1-P1 Closure on `Foundation-0/wc-opti@f1cd2ba34d5a` `round_05/` & Push `main`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. Zero modifications to `round_01..04/`, `round_05/PREREGISTRATION.md`, or `round_05/round5_modal_raw.json`!

## Task
1. Inspect `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R05_R2.md` (exact `R2 P1-1` + `P2-1..10`).
2. Inside `$HOME/Projects/wc-opti` (`HEAD = f1cd2ba34d5a`):
   - **Close `R2 P1-1` completely:** Update `README.md:41` and `experiments/INDEX.md:5` so the `27/27` cell explicitly states both the `D^*+U_64` range (`-12.4%..-44.2%`) AND the all-27 range (`-7.8%..-44.2%`, accounting for `qwen3_14b int4_g64 d_star_id = -7.79%`), and update `round_05/verify.py:1213-1214,1280-1281` + `round_05/test_round5.py:59,85` to strictly enforce the qualified/exact pair (with R5 tamper test verifying that unqualified/wrong range fails!).
   - Close any clean low-risk `P2` items from `AUDIT_WC_OPTI_R05_R2.md` that improve verifier/doc precision without touching immutable files!
3. Verify ALL gates:
   - `git diff 711ccc1eb5df -- round_01 round_02 round_03 round_04 round_05/PREREGISTRATION.md round_05/round5_modal_raw.json` strictly EMPTY (`DIFF_IMMUTABLE=0`)!
   - `3x -I -B` bit-identical (`verify.py`, `--test --require-top-docs`, `test_round5.py`), `aletheia mutate` `100.0%` (`0` survivors), `pytest` ALL PASS, `audit-check` `0` findings (`PYCACHE=0`).
4. Commit and push cleanly to `Foundation-0/wc-opti` `origin/main` (standalone `git -C "$HOME/Projects/wc-opti" push origin main`). DO NOT comment on `wc-opti#2` (R3 audit will stamp `[BLINDED PASS]`).
5. Save receipt to `$HOME/Projects/expedition/scratch/WC_OPTI_R05_R2_FIX_RECEIPT.md`.

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: pushed `origin/main` commit SHA, `R2 P1-1` + `P2` closure summary, `DIFF_IMMUTABLE=0`, `3x -I` + `mutate` kill % + `pytest` + `audit-check 0`, and receipt SHA-256. End final turn with `post_message` + `swarm_wait`.
