# VERDICT: BYPASS_FOUND_FIX_REQUIRED

Cross-family independent adversarial audit of Aletheia Invariant `I3` (`satisfiable-hypothesis` witness guard), auditor `tencent/hy4.1-flash` (zero shared model family with `claude-opus-5-6`). Subject: `publish/aletheia-s168-velocity-engine` HEAD `26f3c71`, `aletheia/hypothesis_witness.py` (597 lines), `aletheia/claims_lock.py` diff, `aletheia/cli.py`, `tests/test_hypothesis_witness_i3.py`. All Lean probes ran with Lean 4.36.0 under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 180`.

Read-only discipline verified: SHA-256 of `hypothesis_witness.py` (`e04f794a…57fa2a`), `claims_lock.py` (`6c3bc2d7…dd48a`), `cli.py` (`21c00ed4…43f73`), and `test_hypothesis_witness_i3.py` (`e1abb765…c032`) match `OPUS56_ALETHEIA_I3_REPORT.md` exactly; 0 `__pycache__` in `publish/`; 0 files modified in `publish/`. Probes live only in `scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/` (0 `__pycache__`, `WEIGHTS=0`).

## 1. What holds (steelman of I3's core)

The core comparison in `PROBE.states` is sound for the telescope it reads. Given a claim whose leading `∀`/`→` binders elaborate to `xs`, a companion is accepted only if its closed theorem type is reducibly defEq to `∃ x₁ : T₁, …, ∃ xₙ : Tₙ, True` (or the final Prop given as a conjunct), with each `Tᵢ` matching `inferType xᵢ` under `withReducible`, and `collectAxioms witness - STANDARD_AXIOMS = ∅`. Lean's kernel therefore certifies a model of the leading premise telescope, and no `sorryAx` or nonstandard axiom can enter the witness.

Confirmed by independent probes in `lean` mode:

| Vector | Result |
|---|---|
| `let`-bound contradictory premise in conclusion (`let h1 := n>10; let h2 := n<5; h1 → h2 → …`) | zeta-reduced by `whnf`; `I3_WITNESS_MISSING`, expected `∃ (n : Nat) (_ : GT.gt n 10) (_ : LT.lt n 5), True` |
| own `abbrev` hiding premises | unfolded; `I3_WITNESS_MISSING` |
| own `@[irreducible] def` hiding premises | `withCanUnfoldPred isOwn` unfolds it; `I3_WITNESS_MISSING` |
| `private theorem t_satisfiable_witness` in same namespace | `I3_WITNESS_MISSING` (Lean private-name mangling; source mode also misses private theorems) |
| companion in outer/sibling namespace | `I3_WITNESS_MISSING` (full `Name` lookup) |
| claim named `foo_satisfiable_witness` | companion chain still checked; vacuous `…_satisfiable_witness_satisfiable_witness (h : False)` is caught by companion mismatch on `foo` |
| dependent binder shadowing `(x : Nat) (x : Int) (h : x < 0)` | alpha-renamed witness accepted (sound); reordered witness refused `I3_WITNESS_MISMATCH` (0/3 premises) |
| witness using `Classical.choice` | `axioms: ["Classical.choice"]`, accepted (standard axiom) |
| witness using `sorry` / custom `axiom` | `I3_WITNESS_UNTRUSTED` (`sorryAx` / `<ns>.bad`), plus `SORRY` / `NONSTANDARD_AXIOM` from source scan |
| empty structure premise `(x : Never)` | `I3_WITNESS_MISSING` |
| `(P : Prop)` with `P := True` companion | accepted; witness must also supply every dependent binder and typeclass instance |

No flaw was found in `states`, in the axiom filter, or in namespace/private-name resolution.

## 2. Real bypasses found (minimal concrete counterexamples)

### B1 — Imported module outside the audited directory hides contradictory premises (`lean` mode, silent)

`adversarial_probes/work/ExternalDef/`, audited tree `Adv/Audited`:

```lean
-- Adv/Evil.lean (same Lake project, outside audited directory)
namespace Evil
def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem proof : Goal := by intro n h1 h2; omega
end Evil

-- Adv/Audited/A.lean (audited, locked)
import Adv.Evil
namespace ExternalDef
theorem t : Evil.Goal := Evil.proof
end ExternalDef
```

`isOwn mods c` in `PROBE` restricts unfolding to modules derived from `scan.files` under `lean_dir` (`["Adv.Audited.A"]`). `Evil.Goal` is therefore opaque to `premises`, and `hasInner` also skips it. Measured output:

```
"ExternalDef.t": {"premises": [], "inner": false, "status": "without_premises"}
i3_findings: []
generate_lock(hypotheses="lean"): PASS; verify_lock: PASS
```

`theorem t` is provable only because no `n` satisfies `n > 10 ∧ n < 5`, yet I3 reports *zero* findings and does not even list it in `conclusions_with_inner_premises`. This is a genuine soundness bypass of I3 on a locked claim under an honestly generated `lean` lock. (It is declared in Opus Limit 3, which confirms it was not fixed; honesty of the declaration does not make it not a bypass.)

### B2 — Contradictory premises nested inside a conclusion (`lean` mode, listed but not refused)

`adversarial_probes/work/InnerConjunction/Adv/A.lean`:

```lean
namespace InnerConjunction
theorem t : (1 : Nat) = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  constructor
  · rfl
  · intro n h1 h2; omega
end InnerConjunction
```

Measured: `"InnerConjunction.t": {"premises": [], "inner": true, "status": "without_premises"}`, `i3_findings: []`, `generate_lock(hypotheses="lean"): PASS`. `conclusions_with_inner_premises` lists the claim, but verification passes. The claim is vacuous in its second conjunct and I3 does nothing about it.

### B3 — Lockfile policy-field downgrade / stripping with recomputed unkeyed hash

`root_sha256 = _root_hash(lock)` is a plain SHA-256 of the lock body with no signature or binding to the I3 mode. Consequences (measured in `adversarial_probes/work/lock_strip/`):

- **A1 naive strip** (delete `satisfiable_hypotheses`, leave hash): `AletheiaError: LOCK_INVALID` — correctly refused.
- **A2 strip + recompute `root_sha256`** on a vacuous tree (`CLASH`, no companion): `verify_lock(tree, lock)` → `PASS, []`; `verify_lock(tree, lock, hypotheses="lean")` → `FAIL, [I3_WITNESS_MISSING]`. So `verify` without the flag silently skips I3 on a vacuous claim.
- **A3 `lean` → `source` downgrade + recompute hash** on `AutoBoundLongName`: `lean` lock → `FAIL [I3_WITNESS_MISMATCH]`; `source` lock → `PASS []`.
- **A4 rename vacuous claim to `private` + consistent lock rewrite**: `private theorem t …` is skipped by `extract_declarations`, lock has 1 innocuous public claim, `verify_lock` → `PASS []`. (Tree-only rename A5 is caught: `DROPPED_DECLARATION`, `UNLOCKED_DECLARATION`.)

These are lockfile-forgery attacks (writer can recompute an unkeyed hash), not failures of Lean term checking; any unsigned lock has this property for all its fields. They are nevertheless real bypasses of the guarantee "`verify` enforces the I3 mode recorded at generation", and the fix is external/CI-side, not mathematical.

## 3. Vector-by-vector verdict table (all 6 requested vectors, both modes)

| # | Vector | `source` | `lean` | Verdict |
|---|---|---|---|---|
| 1 | Lock downgrade/strip/rename | naive strip `LOCK_INVALID`; tree-only rename caught (`DROPPED`/`UNLOCKED`) | same for naive edits; **hash-recomputed strip / `lean`→`source` / private-rename silently pass** | **BYPASS (B3)** |
| 2a | `let` binder hiding contradictory premise | `I3_UNDECIDED` (conservative) | caught (`MISSING`) | hardened |
| 2b | own `abbrev`, `def`, `@[irreducible] def` | `I3_UNDECIDED` if conclusion defined in tree | caught (`MISSING`) | hardened |
| 2c | external imported `def` | definition text not in `scan.files` | **not unfolded, not listed, PASS** | **BYPASS (B1)** |
| 2d | `(P : Prop)` witness `P := True`, empty typeclass / empty structure | rejects undecided scope/autoImplicit | companion must supply all binders/instances; `EmptyStructure` caught (`MISSING`); `PropParamTrue` accepted as genuinely satisfiable | hardened (intent = T4) |
| 2e | `Classical.choice` vs custom axiom / `sorry` | `SORRY` / `NONSTANDARD_AXIOM` from scan | `Classical.choice` accepted; `sorryAx` and custom axiom refused `I3_WITNESS_UNTRUSTED` | cleanly distinguished |
| 2f | premises inside `A ∧ ∀ x, P x → Q x` | listed in `conclusions_with_inner_premises` | listed, **PASS** | **BYPASS (B2)** |
| 3 | `private` companion / outer-namespace companion | `I3_WITNESS_MISSING` | `I3_WITNESS_MISSING` | hardened |
| 4 | telescope reorder / dependent shadowing | conservative `I3_WITNESS_MISMATCH` on alpha-rename (ergonomic false positive) | alpha-equivalence handled via fvar `Expr`; reorder caught `MISMATCH`; diagnostic `expected_statement` can print ambiguous shadowed `(x : …)` | sound; diagnostic gap |
| 5 | T1–T4 peel of 5 declared Limits | see §4 | see §4 | 2×T2/T3, 1×T3+T4, 1×T2, 1×T4 |
| 6 | R4 + Lean E2E | 0 bare `assert`, 0 home paths; 28/28 under `-I -B` and `-I -O -B`; 28/28 with real Lean under `-I -B` | see §5 | reproduced |

## 4. SOP-27 T1–T4 peel of Opus 5.6's 5 declared Limits

Tier key: **T1** localized prototype bug; **T2** ergonomic/API gap; **T3** fixable engineering coverage gap; **T4** genuine mathematical or Gödel–Rice semantic-intent boundary.

| Opus Limit | Tier | Why |
|---|---|---|
| 1. `source` fooled by `autoImplicit` (`elt : Empty` in `AutoBoundLongName`) | **T3** (with T2 mitigation) | Text-only parsing cannot know which free names Lean auto-binds. Fixable by refusing *any* free identifier in premise types (over-rejection) or by mandating `lean` mode on trust paths; not a mathematical boundary, but not fully decidable from text alone without elaboration. |
| 2. `... : False` refutation theorems cannot satisfy I3 | **T2** | Statement-style friction. Re-stating as `(h1 : A) : ¬ B` moves the contradictory hypothesis into the conclusion and allows a witness of `A`. No type-theoretic obstruction; automatable by a companion-form alternative (witness `A`, separately prove `¬ B`). |
| 3. Premises inside conclusions, structure fields, external-module definitions | **T3 + T4 split** | Mechanical exposure of all head-reachable `∀`/`→` behind own `∧`/`∨`/`∃`/`let`/defs, and unfolding all definitions available in `env` (not only `isOwn`), is fixable engineering (**T3**, cf. B1/B2). Deciding which nested propositions are "the intended premises" vs "the conclusion" is **T4** (semantic intent, Rice/undecidable); no computable check can settle it. |
| 4. I3 demands companions for every quantified variable; `studies/velocity-engine` refused in `source` | **T2** | Pure adoption/ergonomics: auto-generate companion skeletons or phase in per-tree. No soundness implication. |
| 5. "Premises can hold together" ≠ "intended premises" | **T4** | Genuine boundary. `PropParamTrue` demonstrates a companion choosing `P := True` while the claim quantifies over arbitrary `P`; there is no decidable predicate over Lean terms for authorial intent, and I3 is deliberately a *satisfiability* guard, not an intent oracle. |

Additional classification: B3 lock downgrade is **T2/T3** (fix by CI passing `--satisfiable-hypotheses lean` explicitly and/or signing/anchoring the mode outside the self-hashed lock), not T4.

## 5. Independent R4 + Lean E2E reproduction (vector 6)

- AST/byte audit of `aletheia/hypothesis_witness.py`: **0 bare `assert`s**, **0 hardcoded home paths**, 0 CRLF, 0 float literals; 597 lines, SHA-256 matches report. Same for `claims_lock.py`, `cli.py`, `tests/test_hypothesis_witness_i3.py`.
- `python3 -I -B tests/test_hypothesis_witness_i3.py`: 28 run, 0 failed, 5 skipped.
- `python3 -I -O -B tests/test_hypothesis_witness_i3.py`: 28 run, 0 failed, 5 skipped.
- `ALETHEIA_LEAN_E2E=1` under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 180` with `python3 -I -B tests/test_hypothesis_witness_i3.py`: **28/28 OK** (5 real-Lean E2E tests included).
- Not independently re-run within this audit's time budget: `tests/run_all.py` (350/0/5) and `-I -O -B` with `ALETHEIA_LEAN_E2E=1`; those numbers are Opus 5.6's, reported here as un-reproduced rather than verified.
- Hygiene: probes dir has 0 `__pycache__`, 0 weight/model files; `publish/` untouched.

## 6. Structural repairs (Law 2b transform-before-close)

1. **B1**: replace `withCanUnfoldPred (fun _ info => isOwn mods info.name)` with unfolding of all non-opaque definitions reachable in `importModules` (or explicitly audit transitive project modules and refuse claims whose conclusion is a non-audited `def` whose body was not checked). Minimal check: if after `whnf` with own-unfolding only the head is a constant `c` with `.defnInfo`, emit `I3_UNDECIDED` instead of `without_premises`.
2. **B2**: recursively traverse `And` / `Exists` / `let` / own `def`s in the conclusion for `∀`/`→` and require witnesses (or refuse `I3_UNDECIDED` on any nested `Forall`). Keep `conclusions_with_inner_premises` as an informative field, not a substitute for refusal.
3. **B3**: have CI always pass `--satisfiable-hypotheses lean` on the verification side (the code already takes `max(locked_mode, flag)`), and bind `satisfiable_hypotheses.mode` into an externally signed/attested policy record rather than trusting the self-hashed lock field alone.
4. **Source-mode ergonomics**: extend `_AUTO_BOUND` rejection to any unresolved identifier in premise types (eliminating `AutoBoundLongName`), and make the shadowed-name diagnostic print disambiguated binder identities.

**Bottom line.** I3's elaborated-telescope witness check is mathematically sound on the fragment it inspects, and name/axiom handling is robust. But three concrete bypasses exist with honestly generated `lean` locks or hash-recomputed lock rewrites (B1, B2, B3), so the reported `PASS_I3_VERIFIED` overstates the guarantee: fix required before treating I3 as an enforced invariant on cross-module Lean trees or self-hashed lockfiles.
