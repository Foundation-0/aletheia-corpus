# Brief: `council-q129-3d-r2` (Blinded External-CLI R2 Audit — S261 / Q129 Arm 3D)

## Mission
Run an independent, blinded Round-2 (`R2`) verification audit of `expedition/track-s261-transverse-interp/arm3d_whitened_platos_key/` via external non-Claude CLI (**`opencode` with `opencode-go/glm-5.3`**; fallback `qwen` with `qwen4-max` using `<=450L` slices — NEVER Claude per `H4`).

## Mandatory Clean-Prompt, Snapshot & Profile Discipline (`SOP-11` / `SOP-20`)
1. Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (bounded slices) for exact `scripts/ext_worker_run.py` flags and fail-closed `rc=2` handling.
2. **ZERO model, vendor, tier, or CLI names inside the blinded prompt sent to the external CLI** (record CLI/model metadata ONLY in `verification/reports/AUDIT_S261_Q129_ARM3D_R2.md` and `verification/AUDIT_LOG.md`).
3. Stage ONE clean read-only snapshot at `$HOME/.cache/aletheia-snaps/s261_arm3d_audit/` (`chmod -R u+w` any prior `r1` dir first, replace cleanly with the current `arm3d_whitened_platos_key/` tree + `AUDIT_S261_Q129_ARM3D_R1.md` findings checklist). Delete the snapshot dir and `rmdir` after verdict!
4. Keep your own coordinator-style context `<300K` (`rg -n` + `<=120L` slices; let the external CLI inspect the full snapshot tree). `PYTHONDONTWRITEBYTECODE=1`. CPU-only (`0` GPU / `0` PyTorch model loads).

## R2 Audit Scope
Have the external CLI independently verify ALL 10 R1 fixes (`P1-1`, `P1-2`, `P2-1..8` from `verification/reports/AUDIT_S261_Q129_ARM3D_R1.md` `d031fc4c`) AND perform a fresh adversarial security/scientific/integrity audit:
- `P1-1`: Global disjointness across all splits including `general_prose` content/stems (`596` prompts, `7,225` tokens, `0` leaks; `R5_09b/c` non-vacuous).
- `P1-2`: `compute_inkling_unembed_gram_f64` unions all `876` active corpus rows with `16,384` strided rows (`17,233` total; `R5_21a/b/c`, numerical parity).
- `P2-1..8`: `PREREG:55` parity + col/row + Arm 3C SHA; `fstat` size/mtime + `dir_fd` `fsync`; NVML `0x1FF`/`0x400` + `mem_ok/fail` (`R5_16b/c`); Inkling `6/6` graft methods (`R5_22`); `cca_reg_*`; dynamic `KG_3D_4` + `unlisted_files` (`R5_19b`); honest `1a` / `FAIL_INTEGRITY_OR_NULL_COLLAPSE` prose & token count (`7,225`).
- Full verifier security & soundness: `3x -I -B --check --test` determinism, strict JSON typing, no silent skips/tautologies, R5 domain-valid controls, honest reporting of `KG_3D_1=FAIL`, `KG_3D_2=PASS` (`6/6` KL red, `mKNN_fail=6/6`), `KG_3D_3=FAIL`, `KG_3D_4=PASS`, and `audit-check` hygiene.

## Outputs & Handoff (`SOP-17`)
1. Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3D_R2.md` (strictly `0` host home path leaks; include exact `P0 | P1 | P2` counts, verdict `PASS` / `NEEDS-FIX`, and external CLI provenance).
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3D_R2.md" --safety-scan --include-host-hygiene`.
3. Append concise R2 receipt + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. Delete `$HOME/.cache/aletheia-snaps/s261_arm3d_audit/` cleanly.
5. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + verdict + `P0|P1|P2` + report path + SHA-256) and `swarm_wait` in the same turn.
