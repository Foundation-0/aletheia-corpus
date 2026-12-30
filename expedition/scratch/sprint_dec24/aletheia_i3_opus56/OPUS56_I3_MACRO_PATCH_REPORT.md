# VERDICT: PASS_I3_MACRO_CLOSED

The Round-2 `MacroGeneratedClaim` bypass is closed in `publish/aletheia-s168-velocity-engine`. `claims-lock generate`, `claims-lock verify` and `audit-check` now refuse it, and all mandatory gates pass on the final code. Nothing was committed or pushed.

One residual limit deserves the auditor's attention. A statement that build-time code plants as a *proof step* of another theorem is still not judged, because Lean's own steps look the same (section 5, first item).

## 1. Root cause and design

I3 took its list of claims from the source text. A theorem made by a macro is not in the text, so nobody asked Lean about it.

**`lean` mode now goes by the compiled modules.** The probe walks every constant of the audited modules (`env.header.moduleData`; imported libraries are not walked). Each constant that is a proposition and was not already asked about is a claim, whatever produced it: `macro`, `macro_rules`, `elab`, `run_cmd`, `addDecl`, `@[ext]`, `instance`, `where` or `let rec`. This is Option A of the brief:

- It goes through the same `judge` pipeline as a written theorem, so it needs a witness (`I3_WITNESS_MISSING`, `I3_WITNESS_MISMATCH`, `I3_INNER_PREMISES`).
- It may rest only on the three standard axioms (`SORRY`, `NONSTANDARD_AXIOM`).
- An accepted one is listed in the lock as `compiled_claims`, with a hash of its elaborated statement. A later difference is the new code `I3_UNSCANNED_CLAIM`.
- Its witness may come from the same macro or stand in the text. A witnessed honest macro theorem passes.
- The probe ends with a `done` line. Without it the run fails with `I3_PROBE_FAILED`, so a truncated answer cannot pass.

**`private` theorems.** `Name.isInternal` is not used as a filter. The `_private.<module>.0.` prefix and macro scopes are stripped only for display and for finding the companion.

**Name spoofing.** No constant is skipped because of its name alone. Lean records a source position for whatever a command wrote, also inside a macro. Such a constant is always a claim, unless it is a structure field. Any other constant is skipped only if its content allows it:

| Skipped if | Typical constant |
|---|---|
| it is true by computation, using premises only as equations between constructors | `f.eq_1`, `C.injEq` |
| its premises are among those of the theorem it was added to, which is judged itself | `t._simp_1` |
| it is a case or induction principle about an arbitrary predicate | `T.casesOn`, `f.induct` |
| it only rebuilds a constructor, or states a constructor's size | `C._flat_ctor`, `C.sizeOf_spec` |
| it has a step name **and** a constant that is not a step is built on it | `t._proof_1` |

So `theorem fake.eq_1 (h1 : n > 10) (h2 : n < 5) : ...` is refused, by macro or by `addDecl`.

**`source` mode** cannot expand anything, so it refuses with `I3_UNDECIDED`: `macro`, `macro_rules`, `elab`, `elab_rules`, `syntax`, `declare_syntax_cat`, notation commands, `run_cmd` and similar, `initialize`, `simproc`, `#eval`, elaborator attributes, any unknown command, and theorems with `where` or `let rec` helpers. The same words in comments, strings, `«elab»` or after a dot are accepted.

## 2. What this continuation changed

The earlier run had made nearly all edits, but its last real-Lean run was cut off. Running it showed two failing cases out of the then 33 in one test. Both were wrong expectations in the test, not faults of the check:

- `StepsInACircle`: two planted steps that only use each other. Both are refused; the test expected one.
- `HonestWhere`: Lean 4.36 compiles a `where` helper stated as `n ≠ 0` to `n = 0 → False`, so `n = 0` really is a premise. The honest case now concludes `n > 5`. The `≠` form is pinned as its own case, `WhereRefutes`, and documented.

Reading the diff showed one gap, now closed: an unused step or a fake induction principle proved with `sorryAx` was skipped silently. It is now reported. Cases `StepSorry` and `InductionSorry` cover it.

## 3. Test matrix

Environment: Lean 4.36.0, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, every Lean run inside `host_resource_guard.py --pool lean`. All results are for the hashes in section 4.

| Gate | Result |
|---|---|
| R4 `-I -B`, `-I -O -B`, `-I -B -W error` (`tests/run_all.py`) | 368 run, 0 failed, in each. The 11 skipped are the real-Lean tests, run in the next two rows |
| Real Lean E2E (`TestRealLean`), `-I -B` | 11/11, 0 skipped |
| Real Lean E2E (`TestRealLean`), `-I -O -B` | 11/11, 0 skipped |
| `planted-faults`, `source` | 21/21 caught, 2/2 controls accepted |
| `planted-faults`, `lean` | 22/22 caught, 4/4 controls accepted |
| Auditor's 23 Round-2 vectors, on a copy | 22 as the auditor saw them; `MacroGeneratedClaim` changed from accepted to refused |
| Forged locks (4 trees x 3 recorded modes) | 12/12 as wanted with `lean` required |
| Claims about real Mathlib predicates | 13/13 honest accepted, 3/3 vacuous refused |

R4 used the stdlib runner; `pytest` was not run separately.

**Round-2 `MacroGeneratedClaim`**, on a copy of the auditor's project with the auditor's own lock:

| Command | Before | After |
|---|---|---|
| `generate --satisfiable-hypotheses lean` | PASS | FAIL `I3_WITNESS_MISSING A.lean:4 MacroGeneratedClaim.macro_t` |
| `verify --satisfiable-hypotheses lean` | PASS | FAIL, same finding |
| `verify` without the flag (the lock records `lean`) | PASS | FAIL, same finding |
| `audit-check --satisfiable-hypotheses lean` | PASS | FAIL |
| `generate --satisfiable-hypotheses source` | not run | FAIL `I3_UNDECIDED` |

**Regression cases the brief asked for**, all with real Lean (36 hidden-claim cases in total: 30 refused, 6 honest ones accepted):

| Case | `lean` | `source` |
|---|---|---|
| `macro` to a vacuous theorem | `I3_WITNESS_MISSING` | `I3_UNDECIDED` |
| `macro` to a `private` vacuous theorem | `I3_WITNESS_MISSING` | `I3_UNDECIDED` |
| `macro` to inner premises (`∧` and `∀`) | `I3_INNER_PREMISES` | `I3_UNDECIDED` |
| `elab` with `addDecl` | `I3_WITNESS_MISSING` | `I3_UNDECIDED` |
| `.eq_1`, `.eq_9`, `._proof_1`, `.induct`, `.brecOn`, `._flat_ctor` spoofs | `I3_WITNESS_MISSING` | `I3_UNDECIDED` |
| `macro` with a vacuous theorem and a bogus witness | `I3_WITNESS_MISMATCH` | `I3_UNDECIDED` |
| Honest macro theorem, no witness | `I3_WITNESS_MISSING` | `I3_UNDECIDED` |
| Honest macro theorem with witness | PASS, listed in the lock | `I3_UNDECIDED` |

**`EntropicMadelung`: zero false positives.** Run on a copy in `macro_patch_verify/gates/pr101/`:

- `verify --axioms --satisfiable-hypotheses lean` and `audit-check` pass against the existing lock.
- 153 claims: 152 witnessed, 1 without premises. 469 compiler-made constants recognised, 0 reported as claims.
- 370 declarations measured for axioms. A regenerated lock is byte-identical to `CLAIMS_LOCK.json`.
- My first attempt failed because I passed the project root instead of `EntropicMadelung/`, the directory the lock covers. I3 reported nothing in that run either.
- `lean4_pr101/` is unmodified: its 21 recorded hashes match and no file in it is newer than the start of this patch.

## 4. Files

| File | Lines | SHA-256 | This patch |
|---|---|---|---|
| `aletheia/hypothesis_witness.py` | 1584 | `1e418667bc0123a79134c0e736d47508db47fd6503451c764cfe359a401ccbeb` | +483 -32 |
| `aletheia/claims_lock.py` | 1132 | `23b2a2541ad70e55cdeb83fcd5c14d4515236265a85a9983c5b3bbf50fe4e4f2` | +21 -5 |
| `tests/test_hypothesis_witness_i3.py` | 958 | `a153a789872182fff2a38721bbb00e612fd43419591f9d27f5f04085f13a36fc` | +213 -5 |
| `tests/test_claims_lock_r5.py` | 581 | `b02ab934e8dbc95dfbe123f3903db15a4b72c3a2b9b7b5d37d48ecfaaa2d6f65` | +10 -10 |
| `aletheia/cli.py` | - | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` | unchanged |
| `aletheia/audit_check.py` | - | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` | unchanged |

`git status` lists the same 22 paths as before the patch, nothing is staged, and every other recorded file has its earlier hash. `find publish -name __pycache__` counts 0. No file in `reaudit_hy4/` was changed.

## 5. Remaining limits (Law 4)

- **Planted proof steps (measured).** An `elab` that adds a vacuous `a._proof_1` with `addDecl`, followed by `theorem a : 1 = 1 := (fun _ => rfl) @a._proof_1`, passes. Lean itself makes steps with contradictory premises in honest proofs, for example in dead branches closed by `omega`, and the compiled constants do not tell the two apart. The statement of a step is no more a claim than that of a `have`. Do not cite a `._proof_N` constant as a result. A step that nothing uses is refused.
- **Unsigned lock.** Without the CI flag, whoever can write the lock can strip its I3 field, rehash it, and `verify` passes. CI must pass `--satisfiable-hypotheses lean`.
- **False positives in large libraries.** On 73 Mathlib modules 27 compiler-made constants were refused and 4474 recognised; on a set of core `Init`/`Std`/`Lean` modules it was 14 against 9646. They are mostly `_simp_N` and `_proof_N` left over from abandoned proof attempts. A project can hit this; it fails closed.
- **`where` and `let rec` helpers** that conclude a negation cannot be witnessed. State them as a `theorem`.
- **New work for users.** `@[ext]` lemmas, for example, now need witnesses in `lean` mode. Existing `lean` locks of projects with accepted compiled claims must be regenerated.
- **Unchanged from before.** I3 shows that premises can hold together, not that they are the intended ones. Library predicates are taken at their word. The walk over conclusions is tested, not proved complete. The self-made tests are no substitute for the independent re-audit.

Evidence is in `macro_patch_verify/`: `r4/`, `logs/e2e_IB.log`, `logs/e2e_IOB.log`, the first run with its two failures in `logs/e2e_IB_try1.log`, `gates/` and `limit/`.
