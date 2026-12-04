# Worker Brief: `fix-opti-r5-r1` (Close All `4/4 P1 + 5/5 P2` on `Foundation-0/wc-opti` Round 05 & Push to `main`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. Zero modifications to `round_01..04/`, `round_05/PREREGISTRATION.md`, or raw Modal JSON files!

## Task
1. Sync `$HOME/Projects/wc-opti` to `origin/main` (`711ccc1eb5df`, fast-forward `git pull --ff-only`). Verify `git status` is clean first.
2. Read `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R05_R1.md` and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R05_R1.md` in full.
3. Close EVERY `P1` (`P1-1..P1-4`) and EVERY `P2` (`P2-1..P2-5`) cleanly:
   - **`P1-1`:** Fix the prose range in `round_05/ROUND_05_REPORT.md` & `INDEX.md` (and `README.md` if present) to accurately reflect `qwen3_14b` (`-12.4%..-44.2%` for `d_star_u64` / `-7.8%..-44.2%` across all `27` cells, derived dynamically from JSON!).
   - **`P1-2`:** Harden `round_05/verify.py` to: (a) cross-check `arm_b.per_projection` `id_eval_*`/`s14_u64_eval_*` strictly against `arm_a` raw values before computing `G4` & Table 4, and (b) enforce comprehensive report/table parity checks (not just 7 needles!).
   - **`P1-3`:** Add cross-doc parity checks in `round_05/verify.py` covering `INDEX.md` & `README.md` (with unit tests & R5 tamper controls!).
   - **`P1-4`:** Relabel Arm C `"fused vs unfused"` in `ROUND_05_REPORT.md`, `INDEX.md`, and `README.md` to explicitly name the exact baseline operators (`GSR-64` / `Block-H16` vs fused Triton kernel).
   - **`P2-1..P2-5`:** Close every P2 cleanly per the R1 report.
   - **IMMUTABLE GUARD:** Verify `git diff 711ccc1eb5df -- round_01 round_02 round_03 round_04 round_05/PREREGISTRATION.md round_05/modal_raw` (or raw JSON path) is strictly EMPTY!
4. Run full verification gates:
   - `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `round_05/verify.py` & tests (0 bare `assert`s, all R5 controls PASS!)
   - `aletheia mutate` on `round_05/verify.py` (`100%` kill rate, `0` survivors!)
   - Full repo `pytest` (`round_01..05` + `tests/`)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti/round_05" --safety-scan` (`0` findings, `0` host paths, `0` secrets, `PYCACHE=0`)
5. Commit cleanly and push directly to `Foundation-0/wc-opti` `main` (standalone `git -C "$HOME/Projects/wc-opti" push origin main`). DO NOT comment on `wc-opti#2` yet — R2 audit will stamp `[BLINDED PASS]`.
6. Write concise receipt to `$HOME/Projects/expedition/scratch/WC_OPTI_R05_R1_FIX_RECEIPT.md`.

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: pushed `origin/main` commit SHA, checklist `4/4 P1 + 5/5 P2` closed, `DIFF_IMMUTABLE=0`, `mutate` kill %, `3x -I` + `pytest` + `audit-check` results, and receipt SHA-256. End final turn with `post_message` + `swarm_wait`.
