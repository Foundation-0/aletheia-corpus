# Continuation: Finish & Open Upstream PRs to `unitaryfoundation/qldpc-challenge` (`P14`, `P17`, `P24`, `Q20`)

You are continuing a nearly completed submission (`vibe / mistral-5-0-nano`) that already prepared ALL exports, witnesses, notes, and PR bodies in `/tmp/qldpc_submit/` and cloned upstream in `/tmp/unitary_qldpc_pr/`.

**DO NOT re-clone `/tmp/unitary_qldpc_pr/` or redo `export.py` unless an actual bug is found!**

## Mandatory External Writing & Upstream Rules (READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` & `/tmp/unitary_qldpc_pr/SUBMIT.md` FIRST!)
- Follow `/tmp/unitary_qldpc_pr/SUBMIT.md` and `/tmp/unitary_qldpc_pr/AGENTS.md` to the letter (one code per PR, official `./qldpc submit` pipeline, exact required flags/metadata, exact Pareto/eligibility rules against current `main`).
- ZERO internal IDs (`V3`, `R1`/`R2`/`R4`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Track S*`, `EXP-*`, `Wave-*`, `Round-*`), ZERO `/home/` paths, ZERO em-dashes (`—`, U+2014).
- Gate EVERY drafted PR body and note file with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) BEFORE submitting AND on live read-back (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body`) AFTER submitting!
- Include `> Automated posting by agentic team with human oversight.` once at the bottom of each PR body.
- Keep CPU light (`<= 2` workers) and zero GPU (`CUDA_VISIBLE_DEVICES=""`).

## Exact Resume Steps
1. Inspect `/tmp/qldpc_submit/` (`P14_dryrun.json`, `P14_dryrun.err`, `dryruns.sh`, `bodies/`, `notes/`) and `/tmp/unitary_qldpc_pr/SUBMIT.md` to see the exact command already validated on `P14`.
2. Finish the dry-runs for `P17.npz`, `P24.npz`, and `Q20.npz` (and check `P14_dryrun.json` verdict). Verify which of the 4 codes strictly qualify / improve the live `main` Pareto frontier and pass ALL `./qldpc submit --dry-run` checks cleanly!
   - If any code does NOT beat current `main` or hits a genuine upstream rule block (e.g., dominated by a newer code merged since snapshot `0ca43ef0`), do NOT force a rejected PR — record the exact reason from the dry-run JSON in the receipt!
3. Check that every note file in `/tmp/qldpc_submit/notes/` and every PR body in `/tmp/qldpc_submit/bodies/` passes `verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) with zero `/home/` paths, zero internal IDs, and honest scope (link to `https://github.com/Foundation-0/math0/pull/366`).
4. For EACH qualifying code (one code per PR, matching `SUBMIT.md`!), run the live `./qldpc submit` (or fork `ahrazzle/qldpc-challenge` + push + `gh pr create --repo unitaryfoundation/qldpc-challenge` if `--submit` opens the PR directly — follow `SUBMIT.md`!).
   - Verify EVERY opened PR body via `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body` -> `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
   - Check `gh pr checks <num> --repo unitaryfoundation/qldpc-challenge` for each opened PR.
5. Write a concise receipt (`<= 50` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md`
   with a table covering `P14 [[168,28,9]]`, `P17 [[204,34,10]]`, `P24 [[288,48,11]]`, `Q20 [[160,44,10]]`: dry-run status, frontier eligibility vs current `main`, PR URL (or exact skip reason), commit SHA, live `apros` gate result, and CI status.
6. Clean up `/tmp/qldpc_submit` and `/tmp/unitary_qldpc_pr` ONLY AFTER all PRs are opened and verified!
