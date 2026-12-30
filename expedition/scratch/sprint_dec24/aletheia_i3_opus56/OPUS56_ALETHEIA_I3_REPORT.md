# Aletheia invariant I3: satisfiable-hypothesis witness

Repo `publish/aletheia-s168-velocity-engine`, branch `feat/claims-lock-and-planted-faults`, HEAD `26f3c71`.
Nothing was committed, pushed or opened as a PR. All earlier uncommitted work is still there: outside the four files
edited below, every `.py` file in `aletheia/` and `tests/` has the SHA-256 it had before the run.

## 1. Files

| File | Change | SHA-256 |
|---|---|---|
| `aletheia/hypothesis_witness.py` | new, 597 lines | `e04f794a285784a4ae9bc5144a411006b1abbdbdfda4c42dbb5f2169ac57fa2a` |
| `aletheia/claims_lock.py` | +46 / -11 | `6c3bc2d73cee27faa671d63f8d89f65ec0e8ee19d96065d3bdbc6a3cb5fdd48a` |
| `aletheia/cli.py` | +5 / -4 | `21c00ed4dfec51f13afcbeee84d49df4354ecedeb8705073490db9dde3143f73` |
| `aletheia/audit_check.py` | +1 / -1 (module list) | `1925f81de4b9572bb173a37c03ef153d11ed460a36591c0b8b2ef1bf2a508045` |
| `tests/test_hypothesis_witness_i3.py` | new, 28 tests | `e1abb765268afa6ee108f0291f2b833ab8639ccf4607e565cc43ba99fbc0c032` |
| `tests/test_claims_lock_r5.py` | +11 / -11 (fault counts) | `604ce421b5cfd99393441737ab0d13309d9c3b2273ec11d50ee7545854624e14` |

`aletheia/claim_witness.py` was audited and not changed. It binds prose and JSON certificates to artifacts and does not
read Lean. The Lean statement logic is all in `claims_lock.py`, which pinned statements but never asked whether the
premises can hold.

## 2. Design

A public claim `t` with any binder or premise needs a companion theorem:

```lean
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := ⟨11, by decide, by decide, trivial⟩
```

Premises at the end may be given as a conjunction instead (`∃ n : Nat, n > 10 ∧ n < 20`).

**Use.** `aletheia claims-lock generate|verify ... --satisfiable-hypotheses {source,lean}`. I3 is opt-in. A lock made with
it records the mode, and `verify` then enforces it without the flag. A `lean` lock cannot be lowered to `source`. Locks
made without I3 have the same format as before.

**How the binding stops a weaker premise.** The claim's premises are read as an ordered list: binders before the colon,
then every leading `∀` and `→`. The companion has to give the same list, in the same order, with the same types.

- A dropped, altered, reordered or added entry is refused.
- A companion with its own binder or premise is refused, since it could itself be vacuous.
- A binder may have another name only if no later type uses either name.

**`source` mode** reads the text and needs no Lean. The companion must be the next declaration, in the same scope, so a
redefinition in between cannot change what the same text means. What it cannot decide is refused as `I3_UNDECIDED`:
section variables, untyped binders, `∀ x > a`, notation declared in the tree, a conclusion defined in the tree.

**`lean` mode** compares elaborated types in the built Lake project.

- It loads the project as data from a separate program, so the project's macros and initializers do not run.
- It unfolds definitions of the audited tree in the conclusion, so `theorem t : Goal` with the premises inside `Goal` is
  still caught.
- It reads the companion's axioms from Lean.

| Code | Meaning |
|---|---|
| `I3_WITNESS_MISSING` | no companion theorem |
| `I3_WITNESS_MISMATCH` | the companion is not about exactly these premises |
| `I3_WITNESS_UNTRUSTED` | the companion rests on `sorryAx` or a non-standard axiom (`lean`) |
| `I3_UNDECIDED` | the text does not settle it; use `lean` (`source`) |

## 3. Planted faults

These are now part of `claims-lock planted-faults`. Each is first locked and verified without I3, which has to succeed.

| Plant | Without I3 | With I3 (`source`) | With I3 (`lean`, Lean 4.36.0) |
|---|---|---|---|
| `contradictory_hyps`: `(h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega` | PASS | `I3_WITNESS_MISSING` | `I3_WITNESS_MISSING` |
| `weakened_witness`: the same claim, companion without `h2` | PASS | `I3_WITNESS_MISMATCH` | `I3_WITNESS_MISMATCH` |
| `missing_witness`: satisfiable claim, no companion | PASS | `I3_WITNESS_MISSING` | `I3_WITNESS_MISSING` |
| `valid_witness` (control) | PASS | accepted | accepted |

`planted-faults studies/velocity-engine`: 8/8 caught, control accepted, source tree unchanged. The ninth fault,
`export_mutation`, was SKIPPED because nanoda and leanexport are not installed. It is not counted as caught.

### Real Lean 4.36.0

```text
'contradictory_hyps' depends on axioms: [propext, Quot.sound]
'fine_satisfiable_witness' does not depend on any axioms
claims-lock generate --axioms                          status=PASS
claims-lock verify --axioms --leanchecker              status=PASS     <- the gap: the kernel replay passes too
claims-lock verify --satisfiable-hypotheses lean       status=FAIL, exit 1
  I3_WITNESS_MISSING Bad.lean:1 contradictory_hyps I3: nothing shows that the premises can hold together
  (contradictory_hyps would pass unseen); expected `theorem contradictory_hyps_satisfiable_witness :
  ∃ (n : Nat) (h1 : GT.gt n 10) (h2 : LT.lt n 5), True`
```

- An exact companion for `contradictory_hyps` cannot be proved: Lean proves its negation. With `sorry` it is refused as
  `SORRY` and `I3_WITNESS_UNTRUSTED`.
- The test table has 51 sources, and Lean accepts every one of them, the contradictory ones included. Each has an
  expected verdict per mode, and all match. They cover typeclass and implicit binders, `Prop`-only premises, nested `∀`/`→`,
  `structure` premises, `where` proofs, universes, keywords in comments and strings, shadowed names and auto-bound variables.
- A project whose macros redefine `∃` and `return` does not change the answer.
- The statement printed as `expected` was put back into Lean for the 24 claims refused at the time: accepted in 24 of 24.
- The probe gives the same two verdicts under Lean 4.29.1, 4.31.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0 and 4.37.1.

## 4. Tests

| Mode | `tests/run_all.py` | I3 tests with real Lean |
|---|---|---|
| `-I -B` | 350 run, 0 failed, 5 skipped | 28/28 |
| `-I -O -B` | 350 run, 0 failed, 5 skipped | 28/28 |
| `-I -B -W error` | 350 run, 0 failed, 5 skipped | 28/28 |

- Before the change: 322 run, 0 failed (measured in `-I -B`). The 28 added are the I3 tests. The JSON summaries of the
  three modes are byte-identical.
- The 5 skipped tests are the real-Lean ones. They need `ALETHEIA_LEAN_E2E=1`, so that the normal suite never starts Lean
  outside the resource guard. The right-hand column is the run with them on.
- **Edited expectations:** `test_claims_lock_r5.py` had fault counts such as `5/5`, now `8/8`, and one test was renamed. The
  unedited file run against the new code fails 7 of 37 tests, each on such a count and nothing else.
- Mutation test of the new module's guards: 24/24 killed. The first run killed 17 of 27; the survivors led to new tests and
  to the removal of redundant guards. On `claims_lock.py`, `test_claims_lock_r5.py` killed 51 of 52; the remaining one is
  killed by the I3 test file.
- 0 bare `assert`, 0 home paths, 0 CRLF, 0 `__pycache__`.

## 5. Limits

1. **`source` mode can be fooled by `autoImplicit`.** Lean binds unknown names by itself. Single letters are refused, but
   with a longer name (`elt : Empty`) a vacuous witness passes `source` and is refused by `lean`. The test case
   `AutoBoundLongName` pins this. `source` also assumes that the tree is built elsewhere. Use `lean` for a claim that matters.
2. **A claim that ends in `False` cannot satisfy I3,** although it may be an honest refutation. State the last premise as
   `¬ B` in the conclusion; the remaining premises can then be witnessed.
3. **Premises deeper in a conclusion are not examined** (`A ∧ ∀ x, P x → Q x`). Those that I3 can see are listed as
   `conclusions_with_inner_premises`. Premises inside structure fields, or behind definitions of modules outside the audited
   directory, are neither examined nor listed.
4. **I3 asks a lot of existing trees.** Any quantified variable counts, also without a hypothesis. In `source` mode
   `studies/velocity-engine` is refused at present, since none of its claims has a companion. That study was not changed.
5. **I3 shows that premises can hold together,** not that they are the intended ones.

# VERDICT: PASS_I3_VERIFIED
