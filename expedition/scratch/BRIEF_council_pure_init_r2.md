# Worker Brief: `council-pure-init-r2` (Cross-Architecture Blinded External R2 Audit of `EXP-PURE-INIT-AXIOM-TOMOGRAPHY`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` + Subscriptions-First (`$0` cloud credits, ZERO Claude!). Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Study dir: `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (closes all `10/10 P1 + 7/7 P2` from `AUDIT_PURE_INIT_TOMO_R1.md`; `91/91` Lean `--fresh RC=0`, `15/15` MIT rescue, `255/255` mutate).
- External CLI lane (cross-architecture vs R1's `hermes/hy4`):
  - Run **`qwen` CLI with `qwen4-max`** (native `qwen` CLI ONLY, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`, NEVER `opencode`; fallback **`commandcode/deepseek-v4-pro`** ONLY if `qwen` errors — ZERO Claude, `$0` cloud credits!).

## Audit Protocol (Zero-Trust Full R2 Verification)
1. Create an isolated read-only snapshot under `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit/r2/` (`PYTHONDONTWRITEBYTECODE=1`, excluding `.lake/`, `chmod -R a-w`).
2. Independently run deterministic checks on the target:
   - Live `lake build` + `leanchecker --fresh RC=0` on BOTH `PureInitTomo` & `VerifyAxioms` (`91/91` thms, `28 [] / 32 [propext] / 0 [Quot.sound] / 31 [propext, Quot.sound]`, `0` forbidden).
   - `3x -I -B` bit-identical (`13/13` tests, `0` asserts, `--check`), `--live-lean --check`, `aletheia mutate 255/255`, `audit-check --safety-scan --lean-audit --allow-project-import PureInitTomo` (`0` findings).
3. Run adversarial zero-trust R2 audit via `scripts/ext_worker_run.py` verifying complete closure of ALL `10/10 P1` + `7/7 P2` from `AUDIT_PURE_INIT_TOMO_R1.md` AND checking for any newly introduced defects or regressions (`0` hardcoded flags, real MIT SHA capture, `Int.instLinearOrderPackage` live probe, strict `--check` vs `--live-lean`, `1e-999`/`-0.0` float guards, `let/have :=` rescue `15/15`, `0` leaks).
   - Classify EVERY finding strictly as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
4. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit`).
5. Write full report (with CLI/model provenance inside report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_PURE_INIT_TOMO_R2.md`
6. Run `audit-check --safety-scan` on `AUDIT_PURE_INIT_TOMO_R2.md` (`0` findings, `0` host paths, `0` secrets).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic Lean/mutate/3x-I parity, `SNAP_GONE=1`, and `AUDIT_PURE_INIT_TOMO_R2.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
