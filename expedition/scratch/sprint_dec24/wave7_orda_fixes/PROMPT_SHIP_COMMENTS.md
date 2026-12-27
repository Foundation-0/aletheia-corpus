Working directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave7_orda_fixes

The previous worker already committed and pushed all 3 Wave-7 fix branches (`Foundation-0/silic0n#12` at `e817fc67`, `Moissanite-Labs/kernels#56` at `b3c61284`, `Moissanite-Labs/weft-loom#57` at `c8387cb9`) and created 5 strict `apros 0/0` gated comment drafts (`draft12.md`, `draft56.md`, `draft57.md`, `draft58.md`, `draft52.md` with `.gate` files).

Tasks:
1. Check via `gh api` whether each of these 5 threads already has our new reply citing those commits (`e817fc67`, `b3c61284`, `c8387cb9`, `80aeb18c`, Wave-8 directives):
   - `Foundation-0/silic0n` PR `#12` (`draft12.md`)
   - `Moissanite-Labs/kernels` PR `#56` (`draft56.md`)
   - `Moissanite-Labs/weft-loom` PR `#57` (`draft57.md`)
   - `Moissanite-Labs/kernels` PR `#58` (`draft58.md`)
   - `Moissanite-Labs/kernels` PR/issue `#52` (`draft52.md`)
2. For any thread that does NOT already have our reply posted, double-check its draft passes `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <draft>` (0 failures, 0 warnings) and check that no duplicate automated footer is introduced, then post it via `gh pr comment` / `gh issue comment --body-file <draft>`.
3. Read back EVERY live posted comment URL via `gh api ... --jq .body`, run `verify_apros_gate.py --dupes --strict` on each live read-back body, and write `SHIP_RECEIPT.md` (<= 25 lines) in this directory listing all 5 commit SHAs, live comment URLs, and `apros 0/0` live read-back results.

Do NOT modify any git repos or push any code. Keep `PYTHONDONTWRITEBYTECODE=1`.
