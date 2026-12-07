# Worker Brief: `council-pure-init-r1` (Blinded External Audit R1 of `EXP-PURE-INIT-AXIOM-TOMOGRAPHY`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` + PI Subscriptions-First rule (ZERO Claude; ZERO paid API credits — use flat-rate CLI subscriptions ONLY!). Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Study dir: `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (`91` Pure-`Init` Lean 4.36.0 thms, `180` live probes, zero-LLM `TAU`-ladder Choice-Eliminator, `165/165` mutate).
- External CLI lane (Subscription-First, Multi-Architecture):
  1. Check if `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md` exists and gives a verified discounted **Hermes `tencent/hy4`** CLI command — if YES, run **`hermes` (`tencent/hy4`)** via `scripts/ext_worker_run.py` for a completely fresh model-family audit!
  2. If `HERMES_HY4_RECIPE.md` is not ready yet or `hermes` errors, use **`hermes` (`deepseek-v4-pro` or `glm-5.3`)** (untouched flat-rate Hermes subscription, NEVER Hermes-4 brain / mid-chat `/model` / API-key plan billing!), with fallback to **`qwen` (`qwen4-max`)** or **`commandcode` (`deepseek-v4-pro`)**.

## Audit Protocol
1. Create an isolated read-only snapshot of `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` under `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit/r1/` (`PYTHONDONTWRITEBYTECODE=1`, excluding `.lake/`, `chmod -R a-w`).
2. Independently run deterministic checks on the target:
   - Live `lake build` + `leanchecker --fresh` on BOTH `PureInitTomo` & `VerifyAxioms` (verify `91` thms, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`)
   - `3x -I -B` on test suite, `aletheia mutate` (`165/165`), `audit-check --safety-scan --lean-audit --allow-project-import PureInitTomo`
3. Run the adversarial zero-trust blinded audit via `scripts/ext_worker_run.py` checking:
   - Are the `180` probes genuinely live Lean 4.36.0 executions (zero mocked/cached data) and do the headline claims (`grind 10/10`, `constructor <;> omega` `n>=3` struct leak, `Nat/Int.instLawfulEqOrd` core-`Init` contagion) match raw `data/axiom_tomography_matrix.json`?
   - Does `src/pure_init_rewriter.py` strictly preserve theorem signatures (cannot silently weaken statements!), honestly refuse non-constructive/statement-level theorems (`3/3 + 1`), and verify every rescue (`56/57`, `15/15` Stage-4 `V4.had4`, `14/15` `su2_ade` MIT) with live Lean + `leanchecker --fresh`?
   - Strict JSON parsing, fail-closed verifiers, non-tautological R5 controls (`10/10`), zero `license:null` contamination, exact parity between `data/`, `STAGE1_VERDICT.json`, and `STUDY_REPORT.md`.
   - Classify EVERY finding strictly as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
4. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/pure_init_tomo_audit`).
5. Write full report (with CLI/model provenance inside the report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_PURE_INIT_TOMO_R1.md`
6. Run `audit-check --safety-scan` on `AUDIT_PURE_INIT_TOMO_R1.md` (`0` findings, `0` host paths, `0` secrets).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic Lean/mutate/3x-I parity, key P0/P1 findings (if any), `SNAP_GONE=1`, and `AUDIT_PURE_INIT_TOMO_R1.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
