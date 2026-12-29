# Blinded 7-Gate Independent Audit (v2): `TcoreRank` (`Init`-Only Lean 4.37.1)

**CRITICAL HARNESS RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- NEVER background `host_resource_guard.py` or write `sleep`/`pgrep` polling loops!
- Run `lake build --wfail`, `lake env lean AxiomAudit.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh TcoreRank` as **THREE SEPARATE synchronous bash commands** (with bash tool timeout >= 300s on `lake build` and `leanchecker`, since `lake build` takes ~70s and `leanchecker --fresh TcoreRank` takes ~160s!).

You are an adversarial, independent verifier auditing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/` prior to shipping it as `studies/fmm-444-remainder-rank17/lean/` on open PR `Foundation-0/math0#440`.
**DO NOT modify any file inside `deliverable/`.** Copy ONLY the 14 files listed in `SHA256SUMS` (plus `SHA256SUMS` itself — NO `.lake/`!) into `$HOME/.cache/aletheia-snaps/tcore_lean_audit/` (NEVER `/tmp`), build and verify from scratch there, and delete `$HOME/.cache/aletheia-snaps/tcore_lean_audit/` after Gate 7.

## 7 Mandatory Gates (Report PASS / PASS_WITH_CAVEATS / FAIL for EVERY gate)
1. **Gate 1 — Checksum & Clean Manifest Integrity:**
   - `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable && sha256sum -c SHA256SUMS)` -> must be `14/14 OK`.
   - Verify `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` has `"packages": []` (`Init`-only), `0` `__pycache__/`, `0` `*.pyc`, `0` ELF binaries (note `.lake/` present in `deliverable/` so shipper excludes `.lake/`).
2. **Gate 2 — From-Scratch Clean Build + `leanchecker --fresh` (3 SEPARATE synchronous commands!):**
   - Copy ONLY the 14 listed files + `SHA256SUMS` into `$HOME/.cache/aletheia-snaps/tcore_lean_audit/`.
   - **Command 2a (`lake build --wfail`, ~70s):**
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --wait-seconds 180 --timeout-seconds 300 -- bash -lc 'cd "$HOME/.cache/aletheia-snaps/tcore_lean_audit" && lake build --wfail'`
   - **Command 2b (`AxiomAudit.lean`, ~3s):**
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --wait-seconds 180 --timeout-seconds 120 -- bash -lc 'cd "$HOME/.cache/aletheia-snaps/tcore_lean_audit" && lake env lean AxiomAudit.lean'`
   - **Command 2c (`leanchecker --fresh TcoreRank`, ~160s):**
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --wait-seconds 180 --timeout-seconds 420 -- bash -lc 'cd "$HOME/.cache/aletheia-snaps/tcore_lean_audit" && lake env "$HOME/.local/bin/leanchecker" --fresh TcoreRank'`
   - Record exact exit codes (`BUILD_RC=0`, `AUDIT_RC=0`, `LEANCHECKER_RC=0`) and wall times.
3. **Gate 3 — Axiom & Trust Boundary Audit:**
   - Inspect `AxiomAudit.lean` directly to confirm it sweeps EVERY constant in namespace `TcoreRank` and fails on any axiom outside `{propext, Quot.sound}`.
   - Independently grep all `.lean` files for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `\bunsafe\b`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`, `Classical\.choice`, `@\[extern`. Confirm ZERO forbidden hits in code.
4. **Gate 4 — Adversarial Statement Non-Vacuity & Mathematical Soundness:**
   - Read `Model.lean`, `Field.lean`, `SNF.lean`, `Witness.lean`, `Lower.lean`, `Summary.lean` directly:
     - (a) `T444` genuinely defines `4×4×4` matrix multiplication (`16×16×16`) and `T444_split` proves `T444 = TA + TB`.
     - (b) `HasRank` and `HasDyadicRank` are non-vacuous standard tensor rank definitions; `F2` has two distinct elements `o ≠ l`; `IntHom.mod2` is a genuine ring hom `Int → F2`.
     - (c) `snf_rank_equiv_int`, `snf_rank_equiv_f2`, `snf_dyadic_equiv` establish genuine two-sided rank equivalence between `TB` and `Tcore`.
     - (d) `tcore_dyadic_rank_le_16`, `dyadic16_odd`, `tcore_int_rank_le_17`, `fmm444_int_rank_le_49`, `coreBin_rank_ge_14`, and `TcoreRank.summary` are non-vacuous and properly linked.
     - (e) `README.md` honestly scopes the lower bound (`14 ≤ R_{𝔽₂}(Tcore)` proved algebraically in Lean; exact `17 ≤ R_{𝔽₂}` belongs to the companion SAT/Z3 refutation in `studies/fmm-444-remainder-rank17/`, NOT claimed as proved in Lean).
5. **Gate 5 — External Prose Gate (`apros`):**
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/README.md` -> must be `0` failures, `0` warnings.
6. **Gate 6 — Hygiene, Zero-Leak & PR #440 Compatibility:**
   - Scan all 14 listed files + `SHA256SUMS` for `/home/`, `shahid`, secrets, em dashes (`—`), `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`).
   - Check `gh pr view 440 --repo Foundation-0/math0 --json state,headRefName,files` to verify PR #440 is OPEN and has zero path conflict with `studies/fmm-444-remainder-rank17/lean/`.
7. **Gate 7 — Cleanup & Source Re-Check:**
   - `rm -rf "$HOME/.cache/aletheia-snaps/tcore_lean_audit"` and re-verify `(cd deliverable && sha256sum -c SHA256SUMS)` = `14/14 OK`.

Write a concise blinded audit report (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/BLINDED_AUDIT_TCORE_LEAN.md` starting with `## VERDICT: PASS` (or `PASS_WITH_CAVEATS` / `FAIL`) and a 7-gate table.
