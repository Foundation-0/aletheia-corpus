# Mission: 3-Architecture Blinded External CLI R3 Audit of `EXP-HALO-LOOM-CREATIVE-PRIME` (`studies/halo_loom_creative_prime/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 (`hermes/hy4`) and R2 (`qwen/qwen4-max`) caught verifier/scope issues that have all been closed (`SHA256SUMS=afba862ccce9aa1b4bf1d7103c0566f06c0b18b8f2fc527042307e4f588f65d5`, `145/145` mutate, `22/22` R5).
Run an independent **3rd-architecture blinded R3 audit** via **`scripts/ext_worker_run.py`** using **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` + parallel `read_file`-only per AGENTS.md Rule 11; fallback `grok` `grok-4.7` if `vibe` hits `rc=3`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r3/` (`chmod -R u+w` any prior dir first; exclude `.lake/build` if present, include ALL study files cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1/R2 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read the snapshot files (`read_file` parallel batches!) and verify:
     - `src/benchmark_xt10.py` live `_extract_13grams()` (`0` exact dups, `290` `eval&harvest`, `34` `eval&keep`), `src/pure_init_purifier_v2.py` & `src/loom_gate_v2.py` nested-comment/string/`⦃⦄`-aware Lean lexer + single-decl rejection of appended decls & `Classical./- x -/choice`, `my_sorry_var` / `1=1` accuracy.
     - `XT-12` per-layer vs mean distinction (`mean_4layer_verdict=PASS_MEAN_AGGREGATE_ONLY` vs `live_h200_4layer_per_layer_all_admit=False`, benign `L20` `cos=-0.086874/-0.099344`, `alpha_sub2=0.264231/0.331512`, `live_l20_vs_handoff_benign_parity=True`, `truss_16x32_handoff_admit=False` NOT framed as compression-only).
     - `frozen_h200_gl16_certifies_1e_10=False` + unrounded FP64 stdlib GL(16) oracle (`1.776e-15`), `tau_edge`/`z_r42` disclosures, SHA-256 adv seed, strict JSON + ancestor `O_DIRECTORY|O_NOFOLLOW` in `halo_env/` & `truss_model/`, configurable SLA & NVML/timing disclosures, Modal `$6.5931` (`ACTIVE_CONTAINERS=0`) & Baseten `$0.002149` (`active_sandboxes=0`), `22/22` R5 controls, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SHA256SUMS`.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`3x -I` bit-identical on `--check`, `--r5-only`, `--skip-baseten` `rc=1`, and tests; `mutate --guards require`; `audit-check --safety-scan --include-host-hygiene --strict-ancestors`; `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R3 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_LOOM_W2_R3.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/halo_loom_w2_audit/r3/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Modal/Baseten calls / ZERO GPU.** **ZERO edits** to `studies/halo_loom_creative_prime/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
