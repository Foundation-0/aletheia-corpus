# Task: Ship Locally Verified `siliquant/kv_serving_guards.py` PR to `Moissanite-Labs/siliquant`

The locally verified code already sits ready in `$HOME/.cache/aletheia-work/siliquant-kv-serving-guards` on branch `feat/kv-serving-stability-guards`.

## Steps (Fast Mechanical PR Shipping — CPU-only, Zero Edits Unless Hygiene Defect Found)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for the PR body style.
2. `cd "$HOME/.cache/aletheia-work/siliquant-kv-serving-guards"`. Inspect `git status` and verify ONLY disjoint new files exist (ZERO edits to `Makefile`, `siliquant/exact_guards.py`, or `tests/test_exact_guards.py` from PR `#196`).
3. Re-verify quickly:
   - `PYTHONPATH=. python3 -I -B siliquant/kv_serving_guards.py`
   - `PYTHONPATH=. python3 -I -O -B siliquant/kv_serving_guards.py`
   - `PYTHONPATH=. python3 -I -B -W error siliquant/kv_serving_guards.py`
   - Run pytest on `tests/test_kv_serving_guards.py` (using `pytest` or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
   - Run `$HOME/.local/bin/aletheia audit-check siliquant/kv_serving_guards.py --safety-scan` and `$HOME/.local/bin/aletheia audit-check tests/test_kv_serving_guards.py --safety-scan` (verify `PASS`, `0` findings, `0` internal IDs like `M2ML-*`/`LPI-*`/`SOP-*`/`Track S*`/`EXP-*`, `0` host paths, `0` AI vendor names).
4. Stage the new files, commit with `git -c user.name="Ahraz Arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add exact-arithmetic KV serving, dropout, rotated-PSD, and carry stability guards"` (NO `Co-Authored-By` trailer!).
5. Push branch `feat/kv-serving-stability-guards` to `origin`.
6. Open PR on `Moissanite-Labs/siliquant` via `gh pr create --repo Moissanite-Labs/siliquant --base main --head feat/kv-serving-stability-guards --title "..." --body-file - <<'EOF'` in crisp `apros` voice (zero internal IDs, zero host paths, zero AI vendor names; state exact scope, verification counts, and note clean disjointness from PR `#196`).
7. Wait up to 90s for GitHub Actions checks (`gh pr checks <num> --repo Moissanite-Labs/siliquant`) and record exact CI status.
8. Delete `$HOME/.cache/aletheia-work/siliquant-kv-serving-guards` (`rm -rf`) ONLY after push + PR URL are verified (`CLEANUP_OK=YES`).
9. Overwrite `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_kv_serving_guards_receipt.txt` (`<=25` lines) preserving the verified boundary metrics plus the live `PR_URL`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR196=YES`, `DEVIN_RW_NATIVE_PUSH=NO`, `SHIPPER=opencode/subq-savant-1.4-free`, `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
