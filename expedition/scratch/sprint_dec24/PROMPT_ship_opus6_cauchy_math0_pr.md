# PR Ship Brief: `opus56_cauchy_binet_faddeev_lean` -> `Foundation-0/math0` (`studies/cauchy-binet-faddeev-pushforward/`)

You are executing a clean build-in-public PR ship (`SOP-11b`, `SOP-14`, `SOP-24` `apros`) of the verified Lean 4 study at `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_cauchy_binet_faddeev_lean/` into `Foundation-0/math0` at path `studies/cauchy-binet-faddeev-pushforward/`.

## Hard Guardrails
- ZERO GPU usage.
- DO NOT read or touch `$HOME/chabi/`, `.env`, SSH keys, or Meta private files.
- ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`, `opus56`), and ZERO model/vendor/CLI names in ANY committed file, README, commit message, or PR body!
- `WEIGHTS=0`, `__pycache__=0`, `.lake/` build caches MUST NOT be committed.
- MUST read `$HOME/.agents/skills/apros/SKILL.md` first and run `verify_apros_gate.py --dupes` (`exit 0`) on ALL public prose (`README.md`, proof notes, PR title, PR body). Include the exact closing footnote on the PR body:
  `> Automated posting by agentic team with human oversight.`

## Steps
1. Read `$HOME/.agents/skills/apros/SKILL.md` and inspect `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_CAUCHY_BINET_FADDEEV_RECEIPT.md` and `opus56_cauchy_binet_faddeev_lean/`.
2. Create a clean git worktree or fresh clone of `Foundation-0/math0` off `origin/main` inside `$HOME/Projects/expedition/scratch/sprint_dec24/ship_cauchy_faddeev_wt/` (do NOT disturb `repos/math0` or any other checkout!).
3. Copy all source, oracle, certificate, README, script, and manifest files (excluding `.lake/`, `__pycache__/`, temp files) into `studies/cauchy-binet-faddeev-pushforward/`.
4. Scrub any `/home/<user>` paths, internal IDs, or model/CLI names if present (`rg` check), run `verify_apros_gate.py --dupes` (`exit 0`) on README/docs/PR title/PR body, and re-verify `sha256sum -c SHA256SUMS` (updating `SHA256SUMS` cleanly if any doc was scrubbed).
5. Re-run the Python oracle `3x` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside the target study folder to confirm byte-identical output, `0` `__pycache__`, `0` bare `assert`s, `0` float literals.
6. Create branch `feat/study-cauchy-binet-faddeev-pushforward` off `origin/main`, commit cleanly, push to `Foundation-0/math0`, and open a live PR via `gh pr create` highlighting the 115 declarations (79 named theorems across 8 `leanchecker`-replayed modules, `34/34` mutant kills, arbitrary-dimension weighted Cauchy-Binet + Faddeev-LeVerrier + commutative-ring matrix determinant lemma `det_add_vecMulVec` + bordered-Gram identity `quadratic_eq_bordered_gram_sum` + the sharp one-sided vs two-sided equivariant chirality catch `moment_two_sided_blind`).
7. Write a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS6_CAUCHY_MATH0_PR_SHIP_RECEIPT.md` with the live PR URL, commit SHA, branch name, `SHA256SUMS` check, and `verify_apros_gate.py` result.
