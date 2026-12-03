# Brief: `council-q129-3e-r1` (Blinded External-CLI R1 Audit — Track S261 / Q129-Arm3-E Simplex Polymerization)

## Mission
Run an independent, blinded Round-1 (`R1`) adversarial verification audit of the newly completed `Q129-Arm3-E` Simplex Polymerization experiment (`arm3e_simplex_polymer/` under `$HOME/Projects/expedition/track-s261-transverse-interpretability/` or `track-s261-transverse-interp/` — locate exact path first!) via external non-Claude CLI (**`qwen` with `qwen4-max` using `<=450L` file slices**, `--max-session-turns 36..48 --max-wall-time 600..1200s`; fallback `opencode / opencode-go/glm-5.3` — NEVER Claude per `H4`).

## Mandatory Clean-Prompt, Snapshot & Profile Discipline (`SOP-11` / `SOP-20`)
1. Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (bounded slices) for exact `scripts/ext_worker_run.py` flags and fail-closed `rc=2` handling.
2. **ZERO model, vendor, tier, or CLI names inside the blinded prompt sent to the external CLI** (record CLI/model metadata ONLY in `verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` and `verification/AUDIT_LOG.md`).
3. Stage ONE clean read-only snapshot at `$HOME/.cache/aletheia-snaps/s261_arm3e_audit/` (`chmod -R u+w` any prior dir first, stage `arm3e_simplex_polymer/` cleanly read-only). Delete the snapshot dir and `rmdir` after verdict!
4. Keep your own context `<300K` (`rg -n` + `<=120L` slices; let the external CLI inspect the snapshot in `<=450L` slices). `PYTHONDONTWRITEBYTECODE=1`. CPU-only (`0` GPU / `0` PyTorch model loads).

## Independent Router Checks + Blinded Audit Scope
1. Independently verify on the source tree:
   - `3x -I -B arm3e_verify.py --check --test` (bit-identical determinism, all `27/27` R5 controls PASS),
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <arm3e_dir> --safety-scan --include-host-hygiene` (0 findings/leaks),
   - Parent/sibling sealed anchor SHAs untouched.
2. Have the blinded external CLI perform a deep adversarial audit of `PREREG_ARM3E.md`, `arm3e_verify.py`, GPU runner/scripts, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`:
   - Strict global disjointness across all splits (zero prompt/entity/target/stem leakage),
   - Exact re-derivation of ALL E1 (`W_white` 6-pair `0.7676`, `6/6` nulls, `4/4` FP shifts `p=0.0020`, `1b=False`), E2 (`2a` synth `3.80x` / `TDT F1=0.9412`, real tSVD; `2b` `SiliQwen2` `P=8` `r=0.9968` `+5.45pp p=0.0005`, `Gemma4` `Had.16.3` `r=0.9493` vs `Block-H4` `0.6600` `3.08x`), and E4 (`M*` `R^2=0.9998`, live full-layer Henrici late rise, Inkling ablation `p=0.0015`) numbers & `KG_3E_1..4` verdicts,
   - Strict JSON typing (`type(x) is int`, `allow_nan=False`, `_strict_json_eq`), domain-valid R5 controls (zero self-throws/early range masks), no silent skips/tautologies, NVML/RSS/VRAM hygiene (`<=4.5 GiB`, `<=2.5 GiB`, `2 MiB` post-exit), clean-room compliance (`simplex-safety/character-counts` has `license:null`, zero copied code!), and prose/JSON parity.

## Outputs & Handoff (`SOP-17`)
1. Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` (zero host path leaks; exact `P0 | P1 | P2` counts, verdict `PASS` or `NEEDS-FIX`, and external CLI provenance).
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R1.md" --safety-scan --include-host-hygiene`.
3. Append concise R1 receipt + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. Delete `$HOME/.cache/aletheia-snaps/s261_arm3e_audit/` cleanly (`chmod -R u+w` + `rm -rf` + `rmdir`).
5. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + verdict + `P0|P1|P2` + key findings + report path + SHA-256) and `swarm_wait` in the same turn.
