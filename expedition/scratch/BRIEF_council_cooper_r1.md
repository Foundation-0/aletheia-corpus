# Mission: Blinded External CLI R1 Audit of `EXP-COOPER-CONJ112-LEAN` (`studies/cooper_conj112_lean/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/cooper_conj112_lean/` via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `vibe` `mistral-large-4-0` if `hermes` fails; **ZERO Claude**).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/cooper_conj112_audit/r1/` (`chmod -R u+w` any prior dir first; exclude `.lake/build` binary cache, include ALL `.lean`, `lakefile.toml`, `lean-toolchain`, `*.py`, `*.json`, `*.md`, `SHA256SUMS`).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO hints to pass!):
   - Instruct the auditor to read ALL snapshot files thoroughly and audit:
     - **Mathematical & Lean `4.36.0` soundness:** Verify exact definitions of `psi(11)=12`, `psi(33)=48`, `psi(55)=72`, Sturm bounds `B(2,11)=2`, `B(30,33)=120`, `B(10,55)=60`, `B(66,55)=396`, exact `q`-series recurrences/eta-quotients/Eisenstein/theta definitions for Cooper `2302.00757` Conjecture 11.2, `T_11`, `U_1 = T_11(X_1)`, the `N=4621` scaling counterexample, and `CooperModularBridgeHyp` (is the bridge hypothesis honest and non-circular, or does it smuggle the conclusion?). Check ALL `274` public theorems for vacuity, tautologies, hidden `Classical.choice`/`sorry`/`native_decide`/`grind`/`axiom`/`opaque`/`set_option`/`#eval`.
     - **Python oracle & verifier (`verify_cooper_conj112.py`, `test_cooper_conj112.py`):** Check zero-shared-code exact `int`/`Fraction` `q`-series computation (`q^60`, `q^240`, `q^120`, `q^800`), static Lean scanner coverage (all `.lean` files + `lakefile.toml` whitelist), `FullEnvAudit` + `#print axioms` single-pass dup/keyset/empty-stderr enforcement, dynamic kill gates, `12` R5 negative controls, strict JSON/subprocess guard wrapping, zero floats/bare asserts.
     - **Docs & PR Draft (`STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `UPSTREAM_PR_DRAFT.md`, `SHA256SUMS`):** Check exact parity, honest scope, zero internal IDs / host paths / leaks in `UPSTREAM_PR_DRAFT.md`.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`cold lake build`, `-DwarningAsError=true`, `leanchecker --fresh`, `3x -I`, `mutate --guards require`, `audit-check --lean-audit --safety-scan --strict-ancestors`, `sha256sum -c SHA256SUMS`) and record exact receipts.
4. Write the full verbatim R1 audit report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_COOPER_CONJ112_R1.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/cooper_conj112_audit/r1/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **DO NOT edit** anything inside `studies/cooper_conj112_lean/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.
- Zero GPU / zero cloud spend.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
