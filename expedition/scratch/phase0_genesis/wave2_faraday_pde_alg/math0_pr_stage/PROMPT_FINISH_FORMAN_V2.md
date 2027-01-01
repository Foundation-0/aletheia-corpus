# Fast Finalizer: Stage `FormanAbelianCayleyHomology` for `Foundation-0/math0` PR (Trophy PR #4)

You are finalizing an ALREADY-BUILT Phase-2 Lean 4.37.1 study in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/math0_pr_stage`.
Time budget is tight (~5 minutes) — **DO NOT** spend time inventing new extra proofs or rewriting from scratch!

## Existing Compiled Artifacts on Disk (REUSE DIRECTLY!)
- `studies/forman-abelian-cayley-homology/FormanAbelianCayleyHomology.lean` (82,056 B — ALREADY compiled with `rc=0`!)
- `/tmp/forman_staging.2c3y1tqW/Link.lean` (16,325 B — optional non-exact integral cocycle addendum; ONLY integrate it if it compiles cleanly with ZERO warnings in `<30s`; otherwise DO NOT let it delay shipping — ship the ALREADY-verified 82 KB `FormanAbelianCayleyHomology.lean`!)
- `studies/forman-abelian-cayley-homology/verify_forman_homology.py` (10,456 B)

## Required Deliverables in `studies/forman-abelian-cayley-homology/` (and `PR_BODY.md` + `STAGE_RECEIPT.md` in `math0_pr_stage/`)
1. **Lean 4.37.1 verification (MUST wrap with `host_resource_guard.py --pool lean`, NEVER call `leanchecker --help`/`-h`!):**
   - Ensure `FormanAbelianCayleyHomology.lean` imports ONLY `Init`, has `0` `sorry`/`admit`/`axiom`, and compiles with:
     `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- lean -DwarningAsError=true -o /tmp/FormanAbelianCayleyHomology.olean FormanAbelianCayleyHomology.lean`
   - Run standalone `leanchecker --fresh` (with `LEAN_PATH=/tmp`) wrapped in `host_resource_guard.py --pool lean --exec -- leanchecker --fresh FormanAbelianCayleyHomology`.
   - Print axioms for every main theorem (`#print axioms`) confirming only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx` or custom axioms! Count exact theorem/lemma total.
2. **R4 3-mode parity on `verify_forman_homology.py`:**
   - Ensure `0` bare `assert`s, `0` floats (exact integer/rational arithmetic), and run all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical stdout and `RC=0`.
3. **Public-hygiene `README.md` (inside `studies/forman-abelian-cayley-homology/`) and `PR_BODY.md` (in `math0_pr_stage/`):**
   - Follow `apros` rules strictly: British English, plain ASCII punctuation (straight quotes, `--` or `-`, no Unicode em-dashes `—` or smart quotes, no AI-slop templates), ZERO `/home/` host paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-0`, `Wave-2`, `N0`/`N1`/`N2`, `Miracle`, `Pilot`), ZERO AI model/vendor/CLI names.
   - Include at the top of `PR_BODY.md` the exact blockquote:
     `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
   - Run `verify_apros_gate.py --dupes --strict` (check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`) on BOTH `README.md` and `PR_BODY.md`, iterating until **0 errors / 0 warnings** (`0/0`)!
4. **Checksums & Leak Scan:**
   - Generate `studies/forman-abelian-cayley-homology/SHA256SUMS.txt` covering `FormanAbelianCayleyHomology.lean`, `verify_forman_homology.py`, `README.md` and verify `sha256sum -c SHA256SUMS.txt` passes `3/3 OK`.
   - Grep all staged files for `/home/`, `shahid`, `LPI-`, `SOP-`, `Phase-0`, `Wave-2`, `codex`, `astra`, `gemini`, `claude`, `mistral`, `grok` -> confirm `0` hits!
5. **Write `STAGE_RECEIPT.md` (`<=40L`) in `math0_pr_stage/`** recording: exact theorem count, `lean -DwarningAsError=true` status, `leanchecker --fresh` status, axiom check, R4 3-mode parity + oracle totals, `SHA256SUMS.txt` check, leak scan (`0`), and `apros --dupes --strict` (`0/0`) for `README.md` & `PR_BODY.md`.
