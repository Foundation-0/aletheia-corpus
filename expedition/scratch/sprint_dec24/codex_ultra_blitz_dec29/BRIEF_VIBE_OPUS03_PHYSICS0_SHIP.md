# Ping-Pong Critique & Verified PR Ship — `Foundation-0/physics0` (Reflection-Cone Many-Body Bounds & 8th-Order Entropy / Charged Area)

Independently verify, adversarially critique, and ship the completed study in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/` to `Foundation-0/physics0` under `studies/reflection-cone-manybody-continuum-bounds/`.

1. **Independent Verification (Do Not Trust Prior Logs Blindly):**
   - Inspect `OPUS_STRIKE03_REPORT.md`, `ManyBodyContinuumBounds.lean`, `run_r4.py`, `R4.txt`, `lean_receipt.txt`, and `cert_*.json`.
   - Run 3-mode R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) on `run_r4.py`, confirming byte-identical stdout matching `R4.txt`, zero floats in the exact verifier path, and `0` bare `assert`s across all staged `.py` files.
   - Verify `ManyBodyContinuumBounds.lean` (`import Init` only, `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh ManyBodyContinuumBounds'`. Record exact theorem count and axiom print output!
   - Write an independent adversarial critique `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/PINGPONG_CRITIQUE_OPUS03.md` auditing: (a) reflection-positivity cone soundness on periodic tori (boundary-bond splitting, mirror-half factor of 2, exact rational Cholesky/LDL^T pivot positivity), (b) why Hubbard $n=7/8$ fails reflection positivity and what boundary assumption changes, (c) 8th-order Pinsker SOS positivity on `[0, 1]` and multi-field charged area proof, and (d) Law-4 novelty (`N0` vs literature, Topsøe 2001 attribution).
2. **Stage Cleanly in `$HOME/.cache/pr_stage/physics0-opus03/`:**
   - Clone `Foundation-0/physics0` fresh (`origin/main`), create branch `feat/reflection-cone-manybody-continuum-bounds`, stage under `studies/reflection-cone-manybody-continuum-bounds/` (`ManyBodyContinuumBounds.lean`, `lakefile.toml`, `lean-toolchain`, `run_r4.py`, verifier scripts, `cert_*.json`, `R4.txt`, `SHA256SUMS`, scrubbed `REPORT.md`, and `README.md`).
   - EXCLUDE `.lake/`, `lake-manifest.json`, `*.log`, `PINGPONG_CRITIQUE_OPUS03.md`, `__pycache__`, and raw `OPUS_STRIKE03_REPORT.md` (publish scrubbed `REPORT.md`).
   - Scrub ALL internal IDs (`Strike 3`, `Opus`, `Door 80`, `META-05`, `LPI-*`, `SOP-*`, `/home/<user>`, model/vendor/CLI names) from staged filenames, `README.md`, `REPORT.md`, and PR body!
3. **Gate Prose (`apros`) & Open PR on `Foundation-0/physics0`:**
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for `README.md`, `REPORT.md`, and `$HOME/.cache/pr_stage/opus03_PR_BODY.md` (OUTSIDE repo!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, and `$HOME/.cache/pr_stage/opus03_PR_BODY.md` until ALL pass `0/0` (zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names). PR body ends with automated-posting disclosure line.
   - Commit cleanly, push standalone, open PR via standalone `gh pr create -R Foundation-0/physics0 --base main --head feat/reflection-cone-manybody-continuum-bounds ...`.
   - Verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
4. **Peer Convergence Check (`Foundation-0/continuum#102/#104` — READ-ONLY, do NOT post comments):**
   - Check latest commit dates/titles on `Foundation-0/continuum` PRs `#102` and `#104` (`gh pr view`) and note in `PINGPONG_CRITIQUE_OPUS03.md` how the new 8th-order Pinsker SOS + multi-charge area bound converges with them!
5. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum/PHYSICS0_OPUS03_PR_RECEIPT.md` with live PR URL, commit SHA, files changed, Lean 4.37.1 receipt, 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/physics0-opus03` and `$HOME/.cache/pr_stage/opus03_PR_BODY.md` after live verification.
