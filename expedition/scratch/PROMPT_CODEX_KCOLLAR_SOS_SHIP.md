You are finishing and shipping a Pure-Init Lean v4.36.0 + exact-Z/Q PR to `Foundation-0/continuum` from the existing workspace `/tmp/continuum_kcollar_sos`.

The Lean module `studies/k-collar-orthoplex-sos/lean/KCollarOrthoplexSOS.lean` (98 theorems/lemmas, 0 sorry) and the exact Python verifier (`verify_ym_orthoplex_sos.py`, `YM_ORTHOPLEX_SOS_CERT.json`) are ALREADY in `/tmp/continuum_kcollar_sos/studies/k-collar-orthoplex-sos/`.

Execute these exact steps cleanly and deterministically:
1. Ensure clean git branch `feat/k-collar-orthoplex-sos` based on `origin/main` in `/tmp/continuum_kcollar_sos`, with `chmod 644 studies/k-collar-orthoplex-sos/verify_ym_orthoplex_sos.py`. Check `git status` so NO stray temp files or `.lake/` artifacts are tracked (`.gitignore` ignores `.lake`).
2. Under `flock /tmp/lean_build.lock`:
   - In `studies/k-collar-orthoplex-sos/lean/`, run `lake build` (must exit 0 with ZERO warnings, ZERO errors; DO NOT pass `-j 1`).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh KCollarOrthoplexSOS` (must exit 0).
   - Run a clean Pure-Init axiom audit confirming EVERY theorem/lemma in `KCollarOrthoplexSOS.lean` uses ONLY `[]` axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `Lean.ofReduceBool`, 0 `sorry`, 0 `native_decide`). If any theorem uses a non-empty axiom or warning, repair it to `[]` and re-run `lake build` + `leanchecker --fresh`.
   - Remove any temporary audit `.lean` file after running it.
3. Verify the exact Python suite `3x -I` from `studies/k-collar-orthoplex-sos/`:
   - `python3 -I -B verify_ym_orthoplex_sos.py`
   - `python3 -I -O -B verify_ym_orthoplex_sos.py`
   - `python3 -I -B -W error verify_ym_orthoplex_sos.py`
   Confirm all 3 runs pass `1270/1270` checks (`failures=0`) with identical `YM_ORTHOPLEX_SOS_CERT.json` SHA-256 (`65e91d3622ae97d68ee53d98ff6e8e1c9e06e54a0483ace7bfef6e0d7e060a2b`).
   - Cross-check key quantitative witnesses between Lean and `YM_ORTHOPLEX_SOS_CERT.json` (k-collar contraction identity, orthoplex dual bound, Motzkin Reznick 3-square & `L(M)=-3`, bounded-multiplier identity).
4. Write `studies/k-collar-orthoplex-sos/README.md` in crisp, direct technical prose (author: Ahraz Arifuddin, British spelling where natural, dense causal exposition, NO stock hype intros, NO internal tracking IDs like Track/EXP/LPI/SOP/CS/AUDIT/Rank, NO `[REDACTED_SECRET:unix_home_path]` paths, NO AI/model/CLI names). State exact scope (Pure-Init Lean v4.36.0 `[]` axioms, exact-Z/Q witnesses, bounded vs unbounded SOS multiplier contrast) and exact reproduction commands.
5. Check if top-level `README.md` or study index in `Foundation-0/continuum` lists studies cleanly; if appropriate without merge risk, keep changes self-contained inside `studies/k-collar-orthoplex-sos/` (or clean minimal index entry if clearly standard).
6. Generate `studies/k-collar-orthoplex-sos/SHA256SUMS` covering all tracked files in `studies/k-collar-orthoplex-sos/` (excluding `SHA256SUMS` itself and `.lake/`) and verify `sha256sum -c SHA256SUMS` passes.
7. Run `$HOME/.local/bin/aletheia audit-check studies/k-collar-orthoplex-sos` (must PASS with 0 leaks, 0 unix_home_path, 0 secrets).
8. Commit cleanly on `feat/k-collar-orthoplex-sos`, push with `git push -q -u origin feat/k-collar-orthoplex-sos` (NO `--force-with-lease`), and open a PR on `Foundation-0/continuum` with `gh pr create` (clear technical title & summary in direct prose, 0 internal IDs/host paths/AI names).
9. Write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kcollar_continuum_lean_pr_receipt.txt` containing:
   - PR URL, branch, commit SHA
   - Lean theorem count & axiom count (`N/N []`), `lake build` + `leanchecker --fresh` RC
   - Python `3x -I` checks count & `YM_ORTHOPLEX_SOS_CERT.json` SHA-256
   - `SHA256SUMS` and `audit-check` results
   - Key verified mathematical theorems (concise bullet list).
