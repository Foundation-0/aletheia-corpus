# Fix Slow VJP in `verify_sop27_l6_split.py`, Push, & Open `Moissanite-Labs/weft` PR

CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean, ZERO `rm -rf`).

## Root Cause Found
The previous worker replaced `@convergence-weaver`'s fast 23-pass causal autograd check in `/tmp/weft_cs1_l6_pr_work/crystalspinor_l6_split/verify_sop27_l6_split.py` with a single-threaded `11,776`-row `is_grads_batched=True` full Jacobian (`torch.set_num_threads(1)`), causing `verify_sop27_l6_split.py` to take >5 min per run!

## Exact Fast Steps (Target < 90s total)
1. Copy the verified fast original `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/verify_sop27_l6_split.py` into `/tmp/weft_cs1_l6_pr_work/crystalspinor_l6_split/verify_sop27_l6_split.py`, removing only internal IDs (`SOP27`/etc.) from docstring/output if any and keeping `Path(__file__).resolve().parent / "L6_SPLIT_VERDICT.json"` (ZERO `/home/` paths, ZERO bare `assert`s, keeping the original fast 23-pass `(logits[:, t] * w).sum().backward(...)` + `future_flip` + Channel-A invariance + `6/6` exact-Q + `6/6` mutant checks!).
2. Verify inside `/tmp/weft_cs1_l6_pr_work/crystalspinor_l6_split/` (with `CUDA_VISIBLE_DEVICES=""`):
   - Run **3x `-I` sequentially**:
     - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_sop27_l6_split.py > /tmp/weft_fast_r1.out`
     - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B verify_sop27_l6_split.py > /tmp/weft_fast_r2.out`
     - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_sop27_l6_split.py > /tmp/weft_fast_r3.out`
     Confirm all 3 exit 0 in seconds and have identical SHA-256 (`max_future_grad_nz == 0` / `future_flip == 0` / `6/6` checks / `6/6` mutants)!
   - Also verify `README.md` doesn't contradict `verify_sop27_l6_split.py`'s description (if `README.md` mentions `is_grads_batched` or full basis Jacobian, adjust that sentence cleanly and re-run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes README.md` to confirm `0 failure(s), 0 warning(s)`!).
   - Regenerate `SHA256SUMS` covering all 12 non-SHA256SUMS files in `crystalspinor_l6_split/`, verify `sha256sum -c SHA256SUMS` 100% OK, 0 `__pycache__`, 0 weights, 0 `/home/` strings.
   - Commit & push to `origin feat/crystalspinor-l6-split-n1`.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` briefly, draft `/tmp/weft_cs1_l6_pr_body.md`:
   - Honest **`N1` Experimental** scope (explicitly holding `N2`), exact RTX 3080 numbers (`1024 bpb` `2.9240` vs RoPE `3.8416` `-0.9176 bpb`; `4x` OOD T2 `+62.891 pp` vs RoPE `+4.948 pp` & `L4` `+14.974 pp`; T3 `93.49%` vs RoPE `35.29%` & `L2` `72.79%`; `813,700` params vs `815,800` RoPE; `0 / 547.3B` OOR [`0 / 5.55T` cumulative], `0` NaN, `W8A8` `+0.00010 bpb`, `143,625 tok/s`, `1,679 MiB` NVML peak, `75.87 W`, `7.682 Wh` board-level NVML, `0 B` / `0 MiB` teardown; live CPU causal autograd `0` future gradient violations + `future_flip == 0.0` + Channel A bit-exact under Channel B precession shift; companion Triton kernels PR `https://github.com/Moissanite-Labs/kernels/pull/45`).
   - Front-and-center caveats: (1) seed-303 truncated grokking (`+1.56 pp` T2, `99.22%` T3; LR hit `0` right as loss crossed `ln 16 = 2.773`), (2) 3 structural upgrades vs `L4`/`L2` (`4.125x` FFN mixer ratio, `8x` `clock_exit`, learnable `ewald_qv_conv`), (3) `+0.021 bpb` `T=256` ID trade (`2.9219` vs RoPE `2.9009`), (4) next ablations before `N2` (`1,800`-upd/`10%`-min-LR + matched-FFN `L4`/`L2`).
   - ZERO `/home/` paths, ZERO internal IDs (`Track S*`/`EXP-*`/`SOP-*`/`CS-*`/`KG-*`/`AUDIT-*`/`LPI-*`), ZERO model/CLI/vendor names, ZERO em dashes; closing footnote `> Automated posting by agentic team with human oversight.`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/weft_cs1_l6_pr_body.md` (`exit 0`, `0` failure / `0` warning).
   - Open PR via `gh pr create -R Moissanite-Labs/weft --base main --head feat/crystalspinor-l6-split-n1 --title "Add N1 experimental split-channel CrystalSpinor model (L6)" --body-file /tmp/weft_cs1_l6_pr_body.md` (check `gh pr list` first in case one exists).
   - Fetch live PR body via `gh pr view <num> -R Moissanite-Labs/weft --json body --jq .body > /tmp/weft_cs1_l6_live_body.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/weft_cs1_l6_live_body.md` (`exit 0`, `0` failure / `0` warning).
4. Write concise (`<=30L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_WEFT_PR_RECEIPT.md` with live PR URL, commit SHA, branch name, `SHA256SUMS` status, `3x -I` stdout SHA-256 + causality check, `apros --dupes` exit 0 pre & post on `README.md` & live PR body, and `WEIGHTS=0`, `PYCACHE=0`, `HOME_LEAKS=0`.
