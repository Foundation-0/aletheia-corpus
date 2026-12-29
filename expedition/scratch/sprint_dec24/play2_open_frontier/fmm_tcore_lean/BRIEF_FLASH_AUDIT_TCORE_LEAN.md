# Blinded 7-Gate Independent Audit: `TcoreRank` (`Init`-Only Lean 4.37.1)

**CRITICAL HARNESS RULE:** NEVER call `self.wait`; run synchronous bash commands only.

You are an adversarial, independent verifier auditing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/` prior to shipping it as `studies/fmm-444-remainder-rank17/lean/` on open PR `Foundation-0/math0#440`.
**DO NOT modify any file inside `deliverable/`.** Copy ONLY the non-`.lake` tracked files into a clean isolated copy under `$HOME/.cache/aletheia-snaps/tcore_lean_audit/` (NEVER `/tmp`), build and verify from scratch there, and delete `$HOME/.cache/aletheia-snaps/tcore_lean_audit/` after Gate 7.

## 7 Mandatory Gates (Report PASS / PASS_WITH_CAVEATS / FAIL for EVERY gate)
1. **Gate 1 — Checksum & Clean Manifest Integrity:**
   - Inside `deliverable/`, run `sha256sum -c SHA256SUMS` (must be `14/14 OK`).
   - Verify `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lake-manifest.json` has `"packages": []` (`Init`-only, zero external dependencies).
   - Verify `deliverable/` has zero `__pycache__/`, zero `*.pyc`, zero ELF binaries (note whether `.lake/` exists in `deliverable/` so the shipper knows to exclude `.lake/` when staging for Git).
2. **Gate 2 — From-Scratch Clean Build + `leanchecker --fresh`:**
   - Copy all files listed in `SHA256SUMS` (plus `SHA256SUMS` itself — NO `.lake/`!) into `$HOME/.cache/aletheia-snaps/tcore_lean_audit/`.
   - Run clean build + axiom audit + `leanchecker --fresh` wrapped via `host_resource_guard.py`:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --wait-seconds 600 --timeout-seconds 900 -- bash -lc 'cd "$HOME/.cache/aletheia-snaps/tcore_lean_audit" && lake build --wfail && lake env lean AxiomAudit.lean && lake env "$HOME/.local/bin/leanchecker" --fresh TcoreRank'`
   - Record exact timings and exit codes (`BUILD_RC=0`, `AUDIT_RC=0`, `LEANCHECKER_RC=0`, 0 warnings).
3. **Gate 3 — Axiom & Trust Boundary Audit:**
   - Independently inspect `AxiomAudit.lean` to confirm it genuinely enumerates every constant in namespace `TcoreRank` and rejects any axiom outside `{propext, Quot.sound}`.
   - Independently grep all `.lean` files for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `\bunsafe\b`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`, `Classical\.choice`, `@\[extern`. Confirm ZERO forbidden hits (distinguishing comments vs code).
4. **Gate 4 — Adversarial Statement Non-Vacuity & Mathematical Soundness (Read Actual Lean Code!):**
   - Inspect `Model.lean`, `Field.lean`, `SNF.lean`, `Witness.lean`, `Lower.lean`, `Summary.lean`, and `Data.lean` directly:
     - (a) Confirm `T444` genuinely defines the `4×4×4` (`16×16×16`) matrix multiplication tensor `(A·B)_{pr} = Σ_q A_{pq} B_{qr}` and `T444_split` genuinely proves `T444 = TA + TB`.
     - (b) Confirm `HasRank` and `HasDyadicRank` are standard tensor rank definitions (`∃ u v w, T i j k = Σ_r u_r i * v_r j * w_r k`, and `2^e * T = Σ_r u_r i * v_r j * w_r k`) — NO hidden vacuity or degenerate ring homomorphism (`IntHom.mod2` genuinely maps `Int -> F2` with `F2` having two distinct elements `o ≠ l`).
     - (c) Confirm `snf_rank_equiv_int`, `snf_rank_equiv_f2`, `snf_dyadic_equiv` genuinely establish two-sided rank equivalence between `TB` and `Tcore` (check unimodular/invertible maps!).
     - (d) Confirm `tcore_dyadic_rank_le_16`, `tcore_int_rank_le_17`, `fmm444_int_rank_le_49`, and `coreBin_rank_ge_14` are non-vacuous and match the exact `TB`/`Tcore` definitions.
     - (e) Confirm `README.md` honestly scopes the lower bound (`14 ≤ R_{𝔽₂}(Tcore)` proved in Lean; exact `17 ≤ R_{𝔽₂}` belongs to the companion SAT/Z3 refutation in `studies/fmm-444-remainder-rank17/`, NOT claimed as proved in Lean).
5. **Gate 5 — External Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/README.md` -> must be `0` failures, `0` warnings.
6. **Gate 6 — Hygiene, Zero-Leak & PR #440 Compatibility:**
   - Scan all non-`.lake` files in `deliverable/` for `/home/`, `shahid`, secrets, em dashes (`—`), `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`).
   - Check `gh pr view 440 --repo Foundation-0/math0 --json state,headRefName,files` to verify PR #440 is OPEN and has zero path conflict with `studies/fmm-444-remainder-rank17/lean/`.
7. **Gate 7 — Cleanup & Re-Verify Source Integrity:**
   - Remove `$HOME/.cache/aletheia-snaps/tcore_lean_audit/` completely and re-verify `(cd deliverable && sha256sum -c SHA256SUMS)` = `14/14 OK`.

Write a concise blinded audit report (`<= 65` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/BLINDED_AUDIT_TCORE_LEAN.md` starting with `## VERDICT: PASS` (or `PASS_WITH_CAVEATS` / `FAIL`) and a 7-gate table.
