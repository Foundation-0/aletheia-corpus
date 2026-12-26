# PR Ship Brief: `opus56_llg_ewald_lean` -> `Foundation-0/math0` (`studies/llg-sphere-contraction-and-causal-ewald/`)

You are executing a clean build-in-public PR ship (`SOP-11b`, `SOP-14`, `SOP-24` `apros`) of the verified Lean 4 study at `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_llg_ewald_lean/` into `Foundation-0/math0` at path `studies/llg-sphere-contraction-and-causal-ewald/`.

## Hard Guardrails
- ZERO GPU usage.
- DO NOT read or touch `$HOME/chabi/`, `.env`, SSH keys, or Meta private files.
- ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`, `opus56`), and ZERO model/vendor/CLI names (e.g., scrub any `"Claude Opus 5.6"` author lines!) in ANY committed file, README, commit message, or PR body!
- `WEIGHTS=0`, `__pycache__=0`, `.lake/` build caches MUST NOT be committed.
- MUST read `$HOME/.agents/skills/apros/SKILL.md` first and run `verify_apros_gate.py --dupes` (`exit 0`) on ALL public prose (`README.md`, proof notes, PR title, PR body). Include the exact closing footnote on the PR body:
  `> Automated posting by agentic team with human oversight.`

## Steps
1. Read `$HOME/.agents/skills/apros/SKILL.md` and inspect `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_LLG_EWALD_LEAN_RECEIPT.md` and `opus56_llg_ewald_lean/`.
2. Create a clean git worktree or fresh clone of `Foundation-0/math0` off `origin/main` inside `$HOME/Projects/expedition/scratch/sprint_dec24/ship_llg_ewald_wt/` (do NOT disturb `repos/math0` or any other worktree!).
3. Copy all source, oracle, fit, certificate, README, script, and manifest files (excluding `.lake/`, `__pycache__/`, temp files) into `studies/llg-sphere-contraction-and-causal-ewald/`.
4. Inspect ALL copied text files with `rg` for `/home/`, `shahid`, `Opus`, `Claude`, `Anthropic`, `Gemini`, `Codex`, `LPI-`, `SOP-`, `KG-`, `EXP-`, `CS-`, `Track S`. Cleanly scrub any matches while preserving exact mathematical content; pass `README.md` / proof prose through `verify_apros_gate.py --dupes` (`exit 0`), and regenerate `SHA256SUMS` if any file was scrubbed (`sha256sum -c SHA256SUMS` MUST exit 0!).
5. Re-verify inside the study directory:
   - Run the Python oracle `3x` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and `fit_expsum.py --check` (if present), verifying byte-identical output and `0` `__pycache__` / `0` bare `assert`s / `0` float literals in the oracle.
   - Verify no `.lake/` or large binaries are tracked (`git status`).
6. Create branch `feat/study-llg-sphere-contraction-causal-ewald` off `origin/main`, commit cleanly, push to `Foundation-0/math0`, and open a live PR via `gh pr create` with an `apros`-verified PR body highlighting the 217 declarations (118 headline theorems, `leanchecker` replay on all 6 modules, `103,414` exact oracle checks + `395` negative controls rejected) AND the sharp mathematical qualifications (both poles fixed & neutral radial direction causing `17%` truncation norm loss by step 4096 without renormalization; cap contraction + renormalization optimal bound $\delta/(1-q)$; `expanding_escape` threshold $\delta/(q-1)$).
7. Write a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS1_LLG_MATH0_PR_SHIP_RECEIPT.md` with the live PR URL, commit SHA, branch name, `SHA256SUMS` status, and `verify_apros_gate.py` result.
