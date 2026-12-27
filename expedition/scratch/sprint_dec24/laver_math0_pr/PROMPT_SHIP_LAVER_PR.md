You are packaging and shipping a newly verified, SHA256-sealed pure-mathematics reconstruction and exact verifier into our public repository `Foundation-0/math0` (`SOP-14` folder-first PR).

Source artifacts (DO NOT alter any mathematical claim or weaken any check):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_laver_second_order/`
- `verify_laver_arith.py` (18 KB, exact `A_1..A_6` 7,487 instances + `A_7..A_10` extensions + negative controls, 0 bare asserts, 3x R4 byte-identical `7c146cbd13362ff9db7af2788e238741c991f7a4eac53be8f9b0e36e07a0d457`)
- `LAVER_SECOND_ORDER_RECONSTRUCTION.md` (17 KB)
- `LaverSecondOrderBlueprint.lean` (11 KB — clearly marked `uncompiled_source` / blueprint!)
- `FINDINGS.md` (2.3 KB)
- `r4_{normal,optimized,warnings}.out`
- `SHA256SUMS`

Tasks:
1. Clone `Foundation-0/math0` (shallow or standard) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/laver_math0_pr/math0` (check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state` and do NOT touch workflows or existing studies). Inspect existing `studies/` directory conventions.
2. Create a clean feature branch `feat/laver-second-order-arithmetic` and add `studies/laver-second-order-arithmetic/` containing:
   - `verify_laver_arith.py` (ensure zero `/home/` host paths, zero bare `assert`s, passes 3x R4 byte-identical stdout!)
   - `LaverSecondOrderBlueprint.lean` (keep clean, ensure zero host paths, clearly tagged in `README.md` as uncompiled Lean 4 blueprint!)
   - `RECONSTRUCTION.md` (cleaned from `LAVER_SECOND_ORDER_RECONSTRUCTION.md`: remove any internal IDs like `SOP-*`/`LPI-*`/`CS-*`/`EXP-Q*`/`Track S*`/`Portal 830` or host paths while keeping 100% of the exact proofs, formulas, Drápal imported-theorem scope honesty, and edge-case catches!)
   - `README.md` (written cleanly in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: concrete, zero em-dashes, honest Law-4 scope noting Drápal's imported homomorphism threshold and the uncompiled Lean blueprint)
   - `SHA256SUMS` verified `OK` (`sha256sum -c SHA256SUMS`)
3. Run strict gates BEFORE pushing:
   - `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout on `verify_laver_arith.py`
   - `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `RECONSTRUCTION.md`, and the PR body file (`0 failures, 0 warnings`)
   - Scan added files for zero `/home/`, zero secrets, zero `__pycache__`, zero internal IDs (`SOP-`, `LPI-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `Portal 830`), zero bare `assert`s.
4. Push `feat/laver-second-order-arithmetic` and open a clean PR on `Foundation-0/math0` (include `*Automated posting by agentic team with human oversight.*` once at the end of the PR body if needed; read back live PR body via `gh pr view --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live read-back!).
5. Write `SHIP_RECEIPT.md` (<= 25 lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/laver_math0_pr/` with PR URL, commit SHA, R4 stdout SHA-256, `SHA256SUMS` status, and live `apros 0/0` receipt.

Keep `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`. Do NOT run `lake build`.
