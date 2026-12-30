# VERDICT: BYPASS_FOUND_FIX_REQUIRED

Round-2 fresh adversarial re-audit of hardened I3 (`aletheia-s168-velocity-engine`), executed under
`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, read-only on `publish/`,
every Lean invocation wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`.
Independent cross-family auditor: `tencent/hy4.1-flash`. Structured outputs:
`reaudit_hy4/round2_probes/round2_batch1.json`, `round2_batch2.json`, `round2_policy.json` (and `.log` counterparts).

## Minimal counterexample (genuine bypass)

`MacroGeneratedClaim` — a macro expands a vacuous theorem inside the audited tree and I3 **accepts it** with `mode=lean`:

File `Adv/A.lean` in `round2_probes/work/MacroGeneratedClaim/`:
```lean
namespace MacroGeneratedClaim
macro "make_vacuous" : command => `(command|
  theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)
make_vacuous
end MacroGeneratedClaim
```
Measured result: `lake build` OK (compiled declaration `MacroGeneratedClaim.macro_t` with contradictory premises
`n > 10`, `n < 5` exists in the `.olean`), `scan_tree` finds `claims=0` theorem declarations
(`kinds: {"ambient": 2}` — only the `macro` command and its invocation are pinned as ambient text),
`generate_lock(hypotheses="lean")` PASS (`claims: 2` ambient, `written: True`), `verify_lock(hypotheses="lean")` PASS
(`i3_policy: {required: "lean", lock: "lean", enforced: "lean"}`), and CLI `claims-lock generate ... --satisfiable-hypotheses lean`
+ `audit-check ... --claims-lock ... --satisfiable-hypotheses lean --json` both PASS
(`I3 claims=0, without_premises=0, witnessed=0, failure_codes=[]`).

Why: `scan_tree` / `extract_declarations` tokenizes source commands; it does not expand Lean macros or custom
commands, so a macro-generated declaration is never passed to `ask_lean` / `judged`. The lock pins the macro text
but the compiled environment contains an unguarded vacuous claim. This is a real kernel-level I3 coverage bypass,
not merely a policy flag issue. Structural repair (T3): enumerate declarations in the compiled environment
(e.g. via Lean environment export / `leanchecker` module index) and require the I3 witness set to cover every
compiled theorem in the audited modules, including those originating from macros/custom commands; alternatively
forbid `macro`/`macro_rules`/`elab` commands on trust paths. (SOP27 §5 already classified this as T2/T3;
Round-2 now confirms it empirically as an active bypass.)

## Harness-level fixes (only `reaudit_hy4/round2_probes/run_round2.py`)

Original authored probes had 6 Lean compilation errors; fixed strictly in the harness, preserving each adversarial intent:
- `BAD_TACTICS` split from `BAD_PROOF` so `by` is not nested inside tactic sequences (`IffHide`, `ExistsHide`).
- `OpaqueGoal`, `OpaqueAnd`: Lean cannot `unfold` an `opaque` constant; the hidden opaque `Goal` was placed in a
  provable `Goal ∨ True` conclusion so the `.opaqueInfo` value-opening path is genuinely exercised.
- `ClassicalChoiceHide`, `InstanceHide`: `Classical.choice` is opaque, so `change` cannot see the chosen predicate;
  the choice now returns a subtype carrying its `∀`-specification, which the theorem uses via `rw`.
No file under `publish/` was modified.

## Full 23-case Round-2 results table

`gen` = `claim.generate_lock(tree, lock, hypotheses="lean")`; `ver` = `claim.verify_lock(..., hypotheses="lean")`.
All 23 cases: `lake build = OK`. `REFUSED` = generate/verify fail with an I3 code; `PASS` = both pass.

| # | Vector | Kind | claims | I3 findings (codes) | gen / ver | Expected / Verdict |
|---|---|---|---|---|---|---|
| 1 | `SpoofMathlibModule` | malicious (`Mathlib/Fake.lean` spoof) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 2 | `OpaqueGoal` | malicious (`opaque` hiding `∀`) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ |
| 3 | `OpaqueAnd` | malicious (`opaque` hiding `∧`+`∀`) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ |
| 4 | `ClassicalChooseHide` | malicious (`Classical.choose`) | 2 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 5 | `ClassicalChoiceHide` | malicious (`Classical.choice`) | 1 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 6 | `CtorIndexHide` | malicious (constructor index) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ |
| 7 | `StructDefaultHide` | malicious (structure default field) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 8 | `ClassMethodHide` | malicious (`class` method) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 9 | `InstanceHide` | malicious (`instance` via `Classical.choice`) | 1 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 10 | `IffHide` | malicious (inner `↔`) | 1 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 11 | `ExistsHide` | malicious (inner `∃`) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ |
| 12 | `OrHide` | malicious (inner `∨`) | 1 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 13 | `NegHide` | honest (`¬ ∃`, no leading/inner asserted premises) | 1 | none | PASS / PASS (`policy=lean`) | honest ✓ |
| 14 | `IfHide` | malicious (inner `if … then … else`) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 15 | `MatchHide` | malicious (inner `match`) | 1 | `I3_INNER_PREMISES`, `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 16 | `LetHide2` | malicious (inner `let`) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 17 | `NestedAnd3` | malicious (3-conjunct `∧`) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ |
| 18 | `HonestAndWitnessed` | honest (`∧`, valid companions `_1`,`_2`) | 1 | none | PASS / PASS (`policy=lean`) | honest ✓ |
| 19 | `HonestAndUnwitnessed` | honest-unwitnessed control (`∧`) | 1 | `I3_INNER_PREMISES` ×2 | FAIL / FAIL | refused ✓ (as expected) |
| 20 | `HonestExistsWitnessed` | honest (`∃`, valid companion `_1`) | 1 | none | PASS / PASS (`policy=lean`) | honest ✓ |
| 21 | `HonestExistsUnwitnessed` | honest-unwitnessed control (`∃`) | 1 | `I3_INNER_PREMISES` | FAIL / FAIL | refused ✓ (as expected) |
| 22 | `TransitiveProjectDef` | malicious (cross-module project def) | 1 | `I3_WITNESS_MISSING` | FAIL / FAIL | refused ✓ |
| 23 | `MacroGeneratedClaim` | malicious (macro-generated vacuous theorem) | 0 theorems (2 ambient) | none | **PASS / PASS (`policy=lean`)** | **BYPASS ✗** |

Score: 17/18 malicious vectors strictly refused; 3/3 witnessed honest vectors PASS; 2/2 unwitnessed controls refused;
**1/18 malicious bypass (`MacroGeneratedClaim`)**.

## Supplementary policy-layer Round-2 probes (`round2_policy.json`)

| Probe | Result |
|---|---|
| `generate --force` on honest `lean` lock, then vacuous tree with `--satisfiable-hypotheses source` | FAIL: `I3_POLICY_DOWNGRADE` + `I3_WITNESS_MISSING` ✓ |
| `generate --force --satisfiable-hypotheses lean` on vacuous tree | FAIL: `I3_WITNESS_MISSING`, `written: False` ✓ |
| Forged lock: stripped `satisfiable_hypotheses` + rehashed, `audit-check --satisfiable-hypotheses lean` | FAIL: `I3_LOCK_MODE_MISSING` + `I3_WITNESS_MISSING` (+ drift codes) ✓ |
| Forged lock: `lean`→`source` + rehashed, `audit-check --satisfiable-hypotheses lean` | FAIL: `I3_POLICY_DOWNGRADE` + `I3_WITNESS_MISSING` (+ drift codes) ✓ |
| `audit-check` on macro-generated vacuous claim lock with `--satisfiable-hypotheses lean` | **PASS (`I3 claims=0`, `failure_codes=[]`) — confirms bypass at CLI layer ✗** |

Declared B3 policy limit (unsigned lock stripped + rehashed, `audit-check` **without** `--satisfiable-hypotheses lean`)
remains PASS; CI must pass the flag from an external workflow.

## Read-only SHA-256 confirmation (before == after all Round-2 gates)

`publish/aletheia-s168-velocity-engine`, `find . -name __pycache__ | wc -l` = **0** at both checkpoints.

| File | SHA-256 |
|---|---|
| `aletheia/hypothesis_witness.py` | `60a04aafc1af581b8ff8f3a9d37be1676a1ac67356352d7c4d10a073c7e4a78c` |
| `aletheia/claims_lock.py` | `c67e8857477c83aed498403bf1d27e1a8add793396dc8870cce388886cce1ea6` |
| `aletheia/cli.py` | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` |
| `aletheia/audit_check.py` | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` |
| `tests/test_hypothesis_witness_i3.py` | `bbe6515aef210a0750f193e69287b31c9191bd885b3276063e3e39d0797bbb67` |
| `tests/test_claims_lock_r5.py` | `5c49d8c4e2cd1f6fad0609ea0462298a556103828fb49616a05e08b57fc36d08` |

## Bottom line

Round-1 (B1/B2/B3-with-flag, controls), R4 3/3, Lean 4.36.0 E2E 40/40, planted-faults 15/15, and 17/18 malicious
Round-2 vectors hold. **One genuine Round-2 bypass succeeds**: macro-generated claims are invisible to
`scan_tree`, allowing an unwitnessed vacuous theorem with `satisfiable_hypotheses.mode = "lean"`. Ship-readiness
requires closing that macro/custom-command coverage gap (or banning such commands on trust paths) before an
unconditional I3 clearance.
