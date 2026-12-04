# Worker Brief: `council-sinkhorn-r1` (Blinded External R1 Audit of `EXP-SINKHORN-JVP-EXACT`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` + Subscriptions-First policy (`$0` cloud credits, ZERO Claude!). Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Study dir: `$HOME/Projects/expedition/studies/sinkhorn_jvp_exact/` (`144` public Pure-`Init` Lean 4.36.0 thms, exact-Q oracle, 5-seed SwiGLU `gauge_free_bilinear` + `Sinkhorn_JVP_U64` + honest `C1/C2/C4_rad` falsifications, `87/87` mutate).
- External CLI lane: **`hermes` (`tencent/hy4`)** per `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md` (`--safe-mode`, timeout `900s`, `$0` cloud credits; fallback `commandcode/deepseek-v4-pro` or `qwen/qwen4-max` ONLY if `hermes` errors!).

## Audit Protocol (Zero-Trust Adversarial R1)
1. Create an isolated read-only snapshot under `$HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit/r1/` (`PYTHONDONTWRITEBYTECODE=1`, excluding `.lake/`, `chmod -R a-w`).
2. Independently run deterministic checks on the target:
   - Live `lake build` + `leanchecker --fresh RC=0` on `SinkhornJvpExact` & `VerifyAxioms` (verify `144` public thms, `packages: []`, `0` `Classical.choice`, `0` `sorryAx`, `0` `grind`/`simp`).
   - `3x -I -B` bit-identical (`0` bare asserts, `18/18` R5), `aletheia mutate` (`87/87`), `audit-check --safety-scan --lean-audit --prereg-check` (`0` findings).
3. Run adversarial zero-trust R1 audit via `scripts/ext_worker_run.py` checking:
   - Exact mathematical validity of `3267 < 4680 < 4761` (`-30.2%` vs `D^*`), `1/9^t` Cayley contraction, `1/3` SiLU non-homogeneity defect, exact `2^4` Rademacher & `H_4` JVP identities, and `0` float/`math.sqrt` leakage in exact-Q oracle!
   - Exact parity between empirical SwiGLU outputs (`C5` `+1.72/+3.87/+5.58 dB`, `C3` `+1.40/+0.94/+1.09 dB`, honest `C1/C2/C4_rad` `FALSIFIED`), `STAGE1_VERDICT.json`, `PREREGISTRATION.md`, and `STUDY_REPORT.md`!
   - Strict JSON parsing, fail-closed verifiers, non-tautological R5 controls, `0` leaks.
   - Classify EVERY finding strictly as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
4. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/sinkhorn_jvp_audit`).
5. Write full report (with CLI/model provenance inside report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_SINKHORN_JVP_R1.md`
6. Run `audit-check --safety-scan` on `AUDIT_SINKHORN_JVP_R1.md` (`0` findings, `0` host paths, `0` secrets).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic Lean/mutate/3x-I parity, key P0/P1 findings (if any), `SNAP_GONE=1`, and `AUDIT_SINKHORN_JVP_R1.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
