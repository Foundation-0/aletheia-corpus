# Open `Moissanite-Labs/weft` PR (`feat/crystalspinor-l6-split-n1`, commit `85a1554`) & Write Receipt

CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean, ZERO `rm -rf`).

Everything is already packaged, committed, checksummed (`12/12 OK`), `apros`-passed on `README.md` (`0 failure(s), 0 warning(s)`), and pushed to `origin/feat/crystalspinor-l6-split-n1` (`85a1554`) in `/tmp/weft_cs1_l6_pr_work`.

## Exact Fast Steps (Target < 90s total)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` briefly.
2. Inside `/tmp/weft_cs1_l6_pr_work/crystalspinor_l6_split/`, run **SEQUENTIALLY** (NEVER concurrently — PyTorch CPU OpenMP thrashes if run in parallel!) with `OMP_NUM_THREADS=4 CUDA_VISIBLE_DEVICES=""`:
   - `sha256sum -c SHA256SUMS`
   - `rg -c '/home/' .` (verify 0 matches)
   - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_sop27_l6_split.py > /tmp/weft_r1.out`
   - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B verify_sop27_l6_split.py > /tmp/weft_r2.out`
   - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_sop27_l6_split.py > /tmp/weft_r3.out`
   - `sha256sum /tmp/weft_r1.out /tmp/weft_r2.out /tmp/weft_r3.out` (verify 3x byte-identical + `max_future_grad == 0.0` + `6/6` checks + `6/6` mutants killed).
   (Note: check if `verify_sop27_l6_split.py` takes `--self-test` or runs mutants by default; run whatever default + mutant mode completes cleanly sequentially.)
3. Check `gh pr list -R Moissanite-Labs/weft --head feat/crystalspinor-l6-split-n1 --json number,url`.
   - Draft `/tmp/weft_cs1_l6_pr_body.md` strictly per `apros` (Raz's voice, honest **`N1` Experimental** scope, exact RTX 3080 numbers, `0 / 547.3B` OOR / `0 / 5.55T` cumulative, live CPU autograd `max_future_grad == 0.00e+00`, link `https://github.com/Moissanite-Labs/kernels/pull/45`, front-and-center disclosure of seed-303 truncated grokking + 3 structural upgrades vs `L4`/`L2` + `+0.021 bpb` `T=256` ID trade + open ablations before `N2`; ZERO `/home/` paths, ZERO internal IDs `Track S*`/`EXP-*`/`SOP-*`/`CS-*`/`KG-*`/`AUDIT-*`/`LPI-*`, ZERO model/CLI/vendor names, ZERO em dashes; end with `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/weft_cs1_l6_pr_body.md` (`exit 0`, `0` failure / `0` warning).
   - Open PR via `gh pr create -R Moissanite-Labs/weft --base main --head feat/crystalspinor-l6-split-n1 --title "Add N1 experimental split-channel CrystalSpinor model (L6)" --body-file /tmp/weft_cs1_l6_pr_body.md` (or edit existing PR if one already exists).
   - Fetch live PR body via `gh pr view <num> -R Moissanite-Labs/weft --json body --jq .body > /tmp/weft_cs1_l6_live_body.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/weft_cs1_l6_live_body.md` (`exit 0`, `0` failure / `0` warning).
4. Write concise (`<=30L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_WEFT_PR_RECEIPT.md` with: live PR URL, commit SHA (`85a1554`), branch name, `12/12` `SHA256SUMS` status, `3x -I` stdout SHA-256 + `max_future_grad == 0.0`, `apros --dupes` exit 0 pre & post on `README.md` & live PR body, and `WEIGHTS=0`, `PYCACHE=0`, `HOME_LEAKS=0`.
