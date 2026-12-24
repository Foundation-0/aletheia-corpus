Stage a clean, agile Pull Request branch for `facebookresearch/atlas-lean` in <= 120 seconds (DO NOT run full `lake build` — GitHub CI runs the full build & linter suite on PR open; focus on 100% clean formatting, exact Meta copyright header, zero `sorry`, and matching merged Erdős PR conventions!).

Steps:
1. Shallow-clone `https://github.com/facebookresearch/atlas-lean.git` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/atlas_fast_push` (`rm -rf` first, `--depth 1`).
2. Point `origin` to `https://github.com/ahrazzle/atlas-lean.git` and create branch `feat/erdos-936-and-977-from-abc`.
3. Inspect ONE existing file in `MathlibExt/` (or whichever directory merged PR #43511 `ErdosStrongPrime` used — check `PR_ANATOMY_BLUEPRINT.md` and `ls` top-level dirs!) to copy the EXACT Meta copyright header, `module` / `public import` / `@[expose] public section` style, and Mathlib import convention (`Lean v4.36.0`).
4. Add a clean, self-contained, zero-sorry Lean 4.36.0 file (e.g. `MathlibExt/Erdos936FromAbc.lean` or matching directory!) containing our already-`leanchecker`-verified Lean 4.36.0 proofs of:
   - Erdős #936 all four parts (`2^n + 1`, `2^n - 1`, `n! + 1`, `n! - 1` eventually not powerful assuming `abc`) — sourced from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos936FromAbc.lean` (ALREADY verified on Lean `v4.36.0`!)
   - Erdős #977 factorial variant assuming `abc` — sourced from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos977FromAbc.lean` (ALREADY verified on Lean `v4.36.0`!)
   - Adapt imports cleanly to `atlas-lean`'s `Mathlib` imports and exact Meta copyright header (`Copyright (c) Meta Platforms, Inc. and affiliates.` / exact header from existing file), zero `sorry`, zero `/home/` paths, zero internal task IDs!
   - If `atlas-lean` requires a small import entry in `MathlibExt.lean` (check if a root import file exists!), add it cleanly!
5. Commit cleanly on `feat/erdos-936-and-977-from-abc` (DO NOT push or open PR — coordinator pushes standalone!).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/PR_BODY_ATLAS.md` (clean `apros` prose, zero internal IDs/host paths, AI assistance disclosed, notes Lean `v4.36.0` `leanchecker` verification and `Foundation-0/math0#190`) and `<=20L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ATLAS_PR_READY.md`.
