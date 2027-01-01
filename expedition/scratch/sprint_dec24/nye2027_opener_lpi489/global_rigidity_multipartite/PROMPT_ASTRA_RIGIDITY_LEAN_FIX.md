# Finish Lean 4.37.1 Compilation & Verification for `LPI-489A` (`studies/complete-multipartite-global-rigidity/`)

Working directory: `./math0_pr_stage/studies/complete-multipartite-global-rigidity/`.
The `--pool lean` lock is now FREE! Your previous run already passed dual R4 3-mode parity (`verify_rigidity_formula.py` + `verify_gale_duality.py`) and `apros 0/0` on `README.md`, `PR_BODY.md`, and `PROOF.md`. `lean_build.log` shows ONLY 14 small tactic errors in `CompleteMultipartiteGlobalRigidity.lean` (10s compile!).

## Tasks
1. Fix ALL 14 errors in `CompleteMultipartiteGlobalRigidity.lean` (keep **ZERO imports**, **ZERO `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`**, keep all `#print axioms` checks clean on standard axioms only!).
2. Run guarded Lean `4.37.1` build & fresh kernel replay (NEVER invoke `leanchecker --help` or `-h`!):
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --min-mem-gib 6.0 --exec -- lean -M 4096 -DwarningAsError=true -o CompleteMultipartiteGlobalRigidity.olean CompleteMultipartiteGlobalRigidity.lean`
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --min-mem-gib 6.0 --exec -- env LEAN_PATH=. leanchecker --fresh CompleteMultipartiteGlobalRigidity`
   - Delete `CompleteMultipartiteGlobalRigidity.olean`, `lean_build.log`, `leanchecker.log`, `VERIFY_RECEIPT.txt` (do NOT leave build junk inside the PR study folder; write verification receipts to `../STAGE_RECEIPT.md` instead!).
3. Generate `SHA256SUMS.txt` covering `CompleteMultipartiteGlobalRigidity.lean`, `PROOF.md`, `README.md`, `verify_rigidity_formula.py`, `verify_gale_duality.py`, and verify `sha256sum -c SHA256SUMS.txt` PASS.
4. Update `README.md` and `PR_BODY.md` with exact theorem count + exact `lean` and `leanchecker --fresh` timings (NO `/home/` paths, NO internal IDs, NO vendor/model names), and re-verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` `0/0 PASS` on `README.md`, `PR_BODY.md`, and `PROOF.md`.
5. Write concise `../STAGE_RECEIPT.md` (`<=40` lines) with exact theorem count, timings, `#print axioms` summary, R4 SHA-256 hashes, `sha256sum -c` status, and `apros` status. Do NOT push or open PR yet.
