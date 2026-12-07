Reading API keys from the system keyring (set them as environment variables to skip this)
Settings for model 'zai-glm-5-3-flash-vibe-free' are ignored: no such model is available.
Tool call denied: file_system.bash (Tool execution denied by approval policy)
All files read. Cross-checks done: Lean axiom coverage (58 comparator + 5 bridges = 63 `#print axioms`, matching the verdict), verdict witness arithmetic (mul witness 44, Bareiss det3 = 8, gradients/Hessians for f, g, f_frac all re-derived correctly), R5 count (32 names = `r5_count`), and SHA-256 values consistent between `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`.

# R1 Audit Report — s241_audit snapshot

**Verdict: PASS WITH FINDINGS**
**Counts: 0 Critical / 0 High / 2 Medium / 4 Low**

Scope note: the snapshot's actual filenames are `test_s241_eshkol_taylor_ad.py` / `verify_s241_eshkol_taylor_ad.py` (the prompt's `test_s241_cpu.py` / `verify_s241.py` do not exist in the tree); all referenced content was audited under the real names.

## Findings

**R1-M1 — Core PSD predicate disagrees with the oracle on the semidefinite boundary.**
- `s241_taylor_ad_core.py` `schur_psd2` (~line 227): returns `False` whenever `m[0][0] <= 0`, so `[[0,0],[0,1]]` (mathematically PSD) is rejected.
- `oracle_s241_independent.py` `oracle_psd2` (~line 212): accepts `a == 0` when `c >= 0` and `det >= 0`, returning `True` for the same matrix.
- `test_s241_eshkol_taylor_ad.py` (~line 117) hard-codes `assertFalse(schur_psd2(zero_a))`, confirming the two implementations are not the same predicate.
- Mechanism: any core-vs-oracle PSD comparison over a corpus containing a zero-leading-minor semidefinite matrix raises `oracle_psd_mismatch` in `verify_s241_eshkol_taylor_ad.py`; the pass criterion "exact equality on all PSD verdicts" is not fully met. Soundness direction is safe (core never false-positives PSD), so this is a fidelity gap, not an unsound certificate.
- Remediation: align `schur_psd2` with the true symmetric-2x2 PSD relation (`a >= 0`, `c >= 0`, `det >= 0`, non-symmetric → `False`) or rename it `schur_pd2_strict_leading` and add the boundary cases to the cross-check corpus.

**R1-M2 — Div-semantics divergence between core and oracle.**
- `s241_taylor_ad_core.py` `ser_div` accepts any denominator series with nonzero `c0` (correct Q[eps]/(eps^3) division).
- `oracle_s241_independent.py` `oracle_expand` (`"div"` branch, ~line 130) refuses any non-constant denominator (`oracle_div_nonconst`).
- Mechanism: a DAG dividing by a variable with nonzero value at the evaluation point is accepted by the core but rejected by the oracle, so "core vs oracle equality on all quotients" only holds on the constant-denominator corpus actually tested (`DAG_U`).
- Remediation: extend the oracle to constant-term division via `oracle_series_quotient` on the seeded series, or document the oracle's restricted domain in PREREGISTRATION.

**R1-L1 — Mislabeled R5 control.** `verify_s241_eshkol_taylor_ad.py` `_float_probe()` (~line 262) returns the string `"0.1"`, not a float; the `float_coeff` and `bareiss_float` probes therefore test string rejection, not float rejection. Real float rejection is covered separately by `to_q`/`_is_int` type checks and the AST float ban, so the control is valid but mislabeled. Remediation: rename to `str_coeff` or add a genuine `0.1` float probe (safe: `ast_audit_source` already bans float constants in audited sources).

**R1-L2 — Axiom-line counter never asserted against an expected total.** `run_lean_audit` (~lines 150–160) increments `checked` per `#print axioms` line but never requires `checked == 63`; a toolchain output-format change could silently pass with fewer lines (partially mitigated by `comparator_missing_output`). Remediation: `require(checked == len(names) + 5)`.

**R1-L3 — Host-path string in preregistration vs "0 host-path leaks" claim.** `PREREGISTRATION.json` line 4 `source_spec` contains `$HOME/Projects/expedition/scratch/...` while `STAGE1_REPORT.md` claims "0 host-path leaks in artifacts". The value is an unexpanded placeholder, so no real path leaked, but the report's absolute claim is overbroad. Remediation: reword the report claim or relativize the spec path.

**R1-L4 — `ac_rfl` usage is not a Lean-core tactic.** `lean/S241/SchurInertia.lean` `dirD2_eq_two_quad` (~line 80) uses `ac_rfl`, which historically lives in Mathlib, conflicting with the "pure Init, zero Mathlib" claim; the recorded RC=0 build (which I cannot re-run here — no shell/lake in this audit sandbox) would only pass if Lean 4.36 core ships it. Remediation: replace with `omega`/`ring`-free explicit rewriting or confirm core availability in the build log.

## Clean areas verified

- **Lean soundness**: no `sorry`/`admit`/`axiom`/`native_decide`/`Classical.choice`/Mathlib imports in any `lean/S241/*.lean`, `Challenge.lean`, or `VerifyAxioms.lean`; `decide`/`by decide` used only on closed arithmetic goals. All 58 comparator theorems plus 5 Challenge bridges are `#print axioms`-covered (63 lines, matching verdict); every spec in `Challenge.lean` is bridged by a non-vacuous proof with positive `nonvacuity_*` witnesses; verifier allowlist is exactly `{propext, Quot.sound}`.
- **Python exactness**: `type(v) is Fraction/int` checks exclude bool and float everywhere on the trust path (`True == 1` rejected); no float/complex/`/`-AST/`**`-AST on trust path; Bareiss uses exact integer `//` with pivot search and singular-column refusal; epoch guards (mismatch, liveness, negativity, bound) all present.
- **Verifier fail-closed behavior**: `--check` uses strict sorted-JSON equality against the stored verdict (tamper → `S241_CHECK_MISMATCH`); malformed JSON, missing `lake` (uncaught `FileNotFoundError`, still non-zero exit), and bad axiom lines all fail non-zero; `--run`/`--check` are mutually exclusive.
- **R5 controls**: all 32 probes hit real guards in core/oracle/AST verifiers — no trivial self-throws or early range masks.
- **Cross-artifact consistency**: PREREGISTRATION, STAGE1_VERDICT, STAGE1_REPORT mutually consistent (hashes, counts 58/63/32, witness values independently re-derived correct).
