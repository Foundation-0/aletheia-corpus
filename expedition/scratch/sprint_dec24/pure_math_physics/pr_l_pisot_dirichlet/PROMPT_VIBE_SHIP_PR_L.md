# Off-Gemini Shipping Task (`SOP-11c`): Open PR L on `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and follow every rule strictly.

## Source Bundle (100% Verified)
Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_l_pisot_dirichlet/`
Contains 5 verified files:
- `PisotDirichletTransferEngine.lean` (132 Lean 4.37.1 pure-Init theorems, 0 imports, 0 sorry/axiom/native_decide, `lean -o RC=0` 82.55s, `leanchecker --fresh RC=0` 142.83s)
- `verify_pisot_dirichlet_transfer.py` (R4 3-mode SHA256 `00e644cc8b73a7117b61e7ee2642c99b4548dfa7c7230bd40adc0fb1a442e78a`)
- `independent_oracle_pisot_dirichlet.py` (R4 3-mode SHA256 `ad4452ff2c22ebf4abd1fafb0adecfabe88a0cc0df018a828b639ce312c7e692`)
- `README_PR_L.md` (already `apros 0F/0W`)
- `SHA256SUMS.txt` (`4/4 OK`)

## Exact Steps
1. Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_l_pisot_dirichlet && sha256sum -c SHA256SUMS.txt` (`4/4 OK`).
2. Clone a fresh clean worktree of `Foundation-0/math0` into `/tmp/pr_l_math0_ship` (`gh repo clone Foundation-0/math0 /tmp/pr_l_math0_ship -- --depth 1`), checkout branch `feat/pisot-no-triple-dirichlet-rescue`.
3. Create folder `studies/pisot-no-triple-dirichlet-rescue/` and copy:
   - `PisotDirichletTransferEngine.lean`
   - `verify_pisot_dirichlet_transfer.py`
   - `independent_oracle_pisot_dirichlet.py`
   - `README_PR_L.md` -> `README.md`
   - Update `SHA256SUMS.txt` inside `studies/pisot-no-triple-dirichlet-rescue/` (if it references `README_PR_L.md`, regenerate cleanly so `sha256sum -c SHA256SUMS.txt` passes `4/4 OK` on `README.md`!).
4. Check `studies/pisot-no-triple-dirichlet-rescue/README.md` with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/pisot-no-triple-dirichlet-rescue/README.md` (`0/0 PASS`).
   Also verify zero `/home/` host paths, zero secrets, zero internal IDs (`LPI-*`, `SOP-*`, `PR L`, `Track S*`), zero vendor/model/CLI names, zero `.olean` / `__pycache__`.
5. Commit cleanly (`Add Pisot-Dirichlet transfer engine study with Lean 4.37.1 kernel verification`), push `feat/pisot-no-triple-dirichlet-rescue` to `origin`.
6. Draft `/tmp/pr_l_body.md` in crisp, honest British-English mathematical prose (with the standard automated-posting blockquote from `apros/SKILL.md`, zero internal IDs/host paths/vendor/model names, unique links, reporting the exact 132-theorem Lean 4.37.1 + `leanchecker --fresh` replay, dual R4 3-mode SHA-256 receipts, Plastic/Tribonacci/Tetranacci all-age laws + signed collapse `E_29=0` vs `U_29=58`, 26-node/38-edge `colDet(I-zA)`, and rank-$m$ Dirichlet rescue with `X^4 - X^3 - 1` `|N(b+1)|=1` at `k=156, l=-10`).
7. Gate `/tmp/pr_l_body.md` with `verify_apros_gate.py --dupes --strict` (`0/0 PASS`).
8. Open PR on `Foundation-0/math0`:
   `gh pr create -R Foundation-0/math0 --base main --head feat/pisot-no-triple-dirichlet-rescue --title "Add Pisot-Dirichlet transfer engine and signed collapse study" --body-file /tmp/pr_l_body.md`
9. Live read-back verify the posted PR body (`gh pr view <NUM> -R Foundation-0/math0 --json body --jq .body > /tmp/pr_l_live_body.md`) with `verify_apros_gate.py --dupes --strict /tmp/pr_l_live_body.md` (`0/0 PASS` — edit PR if needed until `0/0 PASS`!).
10. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/pr_l_pisot_dirichlet/PR_L_MATH0_RECEIPT.md` with PR URL, commit SHA, `sha256sum -c` output, and live `verify_apros_gate.py` receipt.
