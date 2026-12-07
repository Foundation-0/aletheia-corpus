# Brief: `@council-s265-r2` — Blinded External R2 Re-Audit of `Track S265` (`ISPPureInit`, `542` Pure-`Init` Lean 4.36.0 Decls)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (and `AGENTS.md` Rules 11, 20).

## Target & Prior R1 Context
- Target directory: `$HOME/Projects/expedition/track-s265-isp-pure-init/`
- Prior R1 report (`muse / muse-wonder-full-1.0`, `NEEDS-FIX`: `P0=0 | P1=1 | P2=6`): `$HOME/Projects/expedition/verification/reports/AUDIT_S265_ISP_PURE_INIT_R1.md` (`sha256:3e985a416e44be8cd64cd09ba982ce43b57659992a54f1a6bc1e2246ec8971d4`).
- All `7/7` R1 findings (`P1-1` promoting 20 `private` thms -> `542/542` public decls / `376` thms + banning `protected`/`noncomputable`/`private`/`nonrec` + `FULL_ENV_UNEXPECTED_CONST` + `T27` tamper tests, `P2-1..6` incl. `31/31` milestone pins) were closed.

## External CLI Routing (`SOP-11` / `H4` Non-Claude)
- Primary external CLI: **`muse`** (`muse-wonder-full-1.0`, RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + Line 1 `"SINGLE agent; 0 workflow tools"`).
- Fallback (if `muse` fails/rate-limits): **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`).
- Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (fail-closed `rc=2`).
- **CLEAN PROMPT LAW (CRITICAL):** ZERO model, vendor, tier, or CLI names inside the blinded prompt or snapshot! State only the technical R2 verification checklist (confirm closure of `P1-1` & `P2-1..6` and zero new regressions) and the read-only snapshot path `$HOME/.cache/aletheia-snaps/s265_r2_audit/`.

## Router Verification Checklist (Execute & Include in Report)
1. Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/s265_r2_audit/` (`chmod -R a-w` before invoking external CLI; `chmod -R u+w` and `rm -rf` + `rmdir` cleanly AFTER verdict).
2. Independently run router gates on target (`PYTHONDONTWRITEBYTECODE=1`, ZERO modifications to target, ZERO `.lake`/`__pycache__` leftovers):
   - `3x` `python3 -I -B $HOME/Projects/expedition/track-s265-isp-pure-init/verify_isp_pure_init.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> verify bit-identical output + `STAGE1_VERDICT.json` parity + `31/31` R5 + live `/tmp` Lean 4.36.0 `VerifyAxioms` `542/542` + full-env `collectAxioms` `906/906` `0` forbidden/unaudited/unexpected + `31/31` pins.
   - Verify isolated `/tmp` standalone copy run (`--standalone --generate --check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s265-isp-pure-init --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
3. Save full structured R2 audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_S265_ISP_PURE_INIT_R2.md` (run `audit-check <report_path> --safety-scan --include-host-hygiene` on the report itself).
4. Append a concise 1-entry R2 audit receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up snapshot (`chmod -R u+w`, delete + `rmdir`).
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with verdict `PASS`/`NEEDS-FIX`, `P0/P1/P2` counts, closure of `7/7` R1 findings, report path + SHA-256) + `swarm_wait` in the same final turn.
