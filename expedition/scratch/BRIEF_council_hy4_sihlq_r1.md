# Worker Brief: `council-hy4-sihlq-r1` (Cross-Architecture Blinded External R1 Audit of `EXP-HY4-SIHLQ-STEALTH-BBP`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` + Subscriptions-First (`$0` cloud credits, ZERO Claude!). Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Study dir: `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/` (`86` Pure-`Init` Lean 4.36.0 thms, tightened `SIH-Col` `4.516 bpw` net-rate dominance, `200`-trial `certified_rank_growth.py` BBP stealth defense, `161/161` mutate).
- External CLI lane (cross-architecture vs both builder AND hypothesis generator!):
  - Run **`commandcode` (`deepseek-v4-pro`)** via `scripts/ext_worker_run.py` (fallback **`qwen` (`qwen4-max`)** ONLY if `commandcode` errors — ZERO Claude, `$0` cloud credits!).

## Audit Protocol (Zero-Trust Adversarial R1)
1. Create an isolated read-only snapshot under `$HOME/.cache/aletheia-snaps/hy4_sihlq_audit/r1/` (`PYTHONDONTWRITEBYTECODE=1`, excluding `.lake/`, `chmod -R a-w`).
2. Independently run deterministic checks on the target:
   - Live `lake build` + `leanchecker --fresh RC=0` on `Hy4SihlqBbp` & `VerifyAxioms` (verify `86` Pure-`Init` thms, `0` Mathlib/Choice/sorry/grind).
   - `3x -I -B` bit-identical (`11/11`, `0` asserts), `aletheia mutate` (`161/161`), `audit-check --safety-scan --lean-audit --allow-project-import Hy4SihlqBbp` (`0` findings).
3. Run adversarial zero-trust R1 audit via `scripts/ext_worker_run.py` checking:
   - Exact bit-rate accounting of `SIH-Col (k=1, FP16, 4.516 bpw)` vs `SIH-Row (4.844 bpw)` vs `NVFP4`/`BW_16^int`/`Id` (`+5.95/+7.41 dB` net on `L2_gate`, `+0.16/+2.00 dB` net on bulk) AND exactness of `445/466` flip / `0.5*BW16^(12)<=F4` falsification witness!
   - Non-tautological validity of the `200`-trial stealth benchmark (`Cross-Shard 0->200`, `Aliasing 0->200`, `6-Pair Sub-BBP 3->200`, `10-Step Drift 2->200`, `Benign 200/200`, `Null FPR 0.5%/0.0%`, honest `1-pair 2->11/200` boundary) and stdlib `12/12` parity `<=1.6e-13`!
   - Strict JSON parsing, fail-closed verifiers, R5 controls, exact parity between `src/`, `STAGE1_VERDICT.json`, and `STUDY_REPORT.md`, `0` leaks.
   - Classify EVERY finding strictly as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
4. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/hy4_sihlq_audit`).
5. Write full report (with CLI/model provenance inside report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_HY4_SIHLQ_BBP_R1.md`
6. Run `audit-check --safety-scan` on `AUDIT_HY4_SIHLQ_BBP_R1.md` (`0` findings, `0` host paths, `0` secrets).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic Lean/mutate/3x-I parity, key P0/P1 findings (if any), `SNAP_GONE=1`, and `AUDIT_HY4_SIHLQ_BBP_R1.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
