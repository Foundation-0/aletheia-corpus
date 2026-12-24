# Transitive definitions for `claims-lock`

Extends `Foundation-0/aletheia` PR #171 (`feat/claims-lock-and-planted-faults` @ `ebd17ebb`, open).
Prototype in `claims_lock_proto/`: `TransitiveDigest.lean`, `claims_lock_transitive.py`, `test_claims_lock_transitive.py`.

## The gap

`claims-lock` hashes source text inside one tree. `theorem three_small : small 3` keeps the same text when `small` changes in a dependency, and the lock still passes. I confirmed this by running the PR's own code: changes to a helper value, an instance, a notation and a structure field, all in a package, were accepted.

## Design

Two checks that fail in different ways, plus the replay the PR already has.

| Layer | Question | Misses |
|---|---|---|
| Digest lock (new) | Does each claim mean today what it meant when locked? | whether the proof is valid |
| `con-leche --compare` (new, optional) | Does the solution prove a separately written challenge? | an edit to a definition that both sides import |
| Kernel replay (already in #171) | Is the proof valid? | whether the statement is the intended one |

**Digest lock.** `TransitiveDigest.lean` walks every constant a statement reaches and prints its elaborated form. Python hashes each one.

- A theorem contributes only its statement, so proofs may change freely.
- A definition contributes its body; an inductive type contributes its constructors and recursors.
- Bound-variable names, binder brackets, comments and universe parameter names are ignored.
- The axioms of each claim are collected through its proof, so a `sorry` in a dependency shows up.
- Non-core definitions are listed one by one, so a failure names what changed. Core ones share one digest per claim.

**Equivalence is structural, not definitional.** `Base.step + 3` and `3 + Base.step` count as different even though they compute to the same number. `con-leche --compare` refuses that edit too. To accept such a change, a person regenerates the lock.

## Results

15 cases on a three-module project, Lean 4.37.0, each run through all three tools.

| Case | Text lock (#171) | Digest lock | `con-leche --compare` |
|---|---|---|---|
| unchanged; new proof; renamed bound variable; comment; unused definition changed | accepts | accepts | accepts |
| helper value; helper two modules down; instance; structure field dropped | **accepts** | refuses | refuses |
| notation changed | **accepts** | refuses | refuses |
| helper replaced by an equal one | accepts | refuses | refuses |
| claim weakened to `True` | refuses | refuses | refuses |
| `sorry` or axiom in a dependency | **accepts** ¹ | refuses | refuses |
| proof the kernel never checked | refuses ² | **accepts** | refuses |

¹ Run without `--axioms`. That option measures axioms and is meant to catch this; I did not test it here.
² Because the planted code sits in the scanned file, not because the proof is wrong.

The last row is why replay stays mandatory.

**Two traps in `con-leche --compare`, both reproduced:**

1. **Exit status 0 can mean nothing was compared.** If the challenge carries its own proofs instead of `sorry`, it is accepted even when definitions differ. `compare_verdict` therefore requires the line "justified by the solution" for every claim.
2. **A shared import hides an edit.** If challenge and solution import the same changed file, they agree. Only the digest lock remembers the old definition. Otherwise, the challenge must restate its definitions or have its imports pinned.

**Scale.** One Mathlib statement (`riemannZeta_one_sub`, Lean 4.33.1) reached 4,980 constants: 15 s to export, 1.6 s to hash, a 0.86 MB section. For Mathlib projects I recommend one digest per external module (367 here) in place of 4,187 separate entries. The prototype does not do this yet.

## PR plan

1. Add `TransitiveDigest.lean` as package data and `claims_lock_transitive.py` beside `claims_lock.py`.
2. `claims-lock generate --transitive` writes the section to its own file, leaving the v1 schema and existing locks untouched.
3. `claims-lock verify --transitive` rebuilds the section and adds its findings. Missing Lean or an unbuilt project is an error, never a pass.
4. `claims-lock verify --challenge FILE` exports both sides, runs `con-leche --compare` and applies `compare_verdict`. It needs Lean 4.37's tools; 4.36's `con-leche` was only used on exported files.
5. Reuse #171's `_finding`, `AletheiaError` and `STANDARD_AXIOMS` in place of the prototype's copies.
6. Add the 15 cases to CI as a job that installs Lean, and the per-module digest from "Scale".

New codes: `STATEMENT_CHANGED`, `DEFINITION_CHANGED`, `TOOLCHAIN_DEFINITION_CHANGED`, `AXIOM_NOT_ALLOWED`, `CLAIM_ADDED`, `CLAIM_REMOVED`, `COMPARE_REFUSED`, `COMPARE_NOT_JUSTIFIED`. `TOOLCHAIN_DRIFT` keeps its meaning.

## Limits

- The digest trusts Lean's reader for `.olean` files and trusts that they were built from the sources. CI should build from clean.
- A Lean upgrade may change core definitions, so the lock must be regenerated then.
- It pins what a definition is, not whether it is the right one. A wrong definition locked on day one stays wrong. Sanity theorems, as in Glazer's `ComparatorTest.lean`, address that.
- Compiler-only attributes such as `implemented_by` and reducibility hints are not hashed, because the kernel does not read them.

## Sources

- `elliotglazer/diophantine-z-q` @ `1060df7d`: challenge files, the `con-leche --compare` step, planted wrong solutions (a `sorry` and a `True` per challenge). It has no licence file at its root, so this is cited and no code was taken.
- `dawncx0825/jsp-000230-erdos-267`, branch `palomar-verification`: a small `Challenge` / `Solution` / `comparator.json` layout, which is the model for `--challenge`.
- `anthropics/crypto-notes` `tools/lean`: elaborated-term hashing, already credited in #171.

## Receipt

```
python3 -I -B test_claims_lock_transitive.py --lean-bin <toolchain>/bin --claims-lock-src <aletheia checkout of #171>
```

Passed in `-I -B`, `-I -O -B` and `-I -B -W error`, 12 to 15 s each, identical output, no bare `assert`.
Receipt `cdcbbf20ffa205142192e6241c30226d8bf6de33eb5d13cce101793b74125817`.
