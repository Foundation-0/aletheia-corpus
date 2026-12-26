# Receipt: Upstream PR #2599 — Erdős 361 involution reduction

- **PR URL:** https://github.com/1337isnot1337/solved-conjectures/pull/2599 (OPEN)
- **Commit SHA:** `a273e7f49ae6068a058718ca5fac09f57329dabc`
- **Branch:** `feat/erdos-361-involution-d-gt-half` (pushed to `ahrazzle/solved-conjectures`)
- **Files:** `results/erdos-361-involution/{README.md, Erdos361Involution.lean, verify_erdos361_wall.py, verify_q3_and_neighbors.py, lakefile.toml, lean-toolchain, lake-manifest.json, .gitignore}`

## Verification

- **Lean:** `lake build` RC=0; `leanchecker --fresh Erdos361Involution` RC=0; axioms = `propext`/`Classical.choice`/`Quot.sound` only; 0 `sorry`/`admit`/`native_decide`/`unsafe`. Toolchain `leanprover/lean4:v4.35.0`, `-M8192`.
- **Wall script** (`verify_erdos361_wall.py`): 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), identical stdout SHA-256 `f20cc041…69065`, **9696 gates passed / 0 failed**, 0 bare asserts, 0 `__pycache__`.
- **Q3 script** (`verify_q3_and_neighbors.py`): 3x R4 parity, identical stdout SHA-256 `96ecdf99…19466`, **43 gates passed / 0 failed**, 0 bare asserts, 0 `__pycache__`.

## Leak scan

`rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia|swarm|kaizen' results/erdos-361-involution` → **0 hits**. `git status` shows only the 8 clean files (0 `.lake/`, 0 `__pycache__`).

## teorth/erdosproblems finding

Repo stores **metadata only** in `data/problems.yaml` — no problem statement text, no `n/3` typo in any repo file. The typo lives only on the rendered site erdosproblems.com/361. No issue opened there (nothing to fix in-repo). Open issue #746 ("Exact values for c=1/2") exists; our results extend it to all even n ≤ 96.

## Outreach draft

Saved to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OUTREACH_ERDOS361_AUTHORS_AND_FORUM.md` (Draft A: arXiv:2612.28414v1 authors; Draft B: erdosproblems.com/361 comment; plus teorth finding).

## Cleanup

Scratch clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_1337_361` removed after confirming PR URL. **Cleanup = YES.**
