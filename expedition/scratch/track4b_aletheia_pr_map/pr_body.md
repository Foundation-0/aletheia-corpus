A Lean 4 proof can compile and still be a cheat. `lake build` returns 0 on a proof replaced by `sorry`, on a new `axiom ... : False`, on a theorem whose conclusion was weakened to `True`, and on a definition stubbed out with all-zero `Unit` values. Lean accepts all four because each is still valid Lean.

This PR adds `aletheia claims-lock`, which pins the statements a tree makes and refuses the tree when any of them drift.

## What it does

`aletheia claims-lock` has three subcommands.

- `generate` writes a lockfile. It pins each statement (theorem/lemma), each signature and body (def/abbrev/instance), whole declarations (structure/inductive/axiom and kin), meaning-changing commands (`import`, `notation`, `attribute`) as ambient entries, and the scope each declaration is read in. Hashes are SHA-256 over normalized source. Theorem proofs stay free to change.
- `verify` exits 1 on any drift from the lock, on `sorry`, on non-standard axioms, or on all-zero `Unit` stubs.
- `planted-faults` plants the four cheats above in temporary copies and exits 1 unless `verify` catches each one for its own reason, so a verifier that refuses everything fails too.

Optional flags: `--axioms` asks Lean (`#print axioms`) about every public declaration, `--leanchecker` replays the built project in Lean's kernel, and `--secondary-kernel` has nanoda check an export of the claims.

## Checks

- On the `definition` tree the lock pins 256 entries.
- `lake build` returns 0 on all four planted cheats; `claims-lock verify` catches 4/4, each for its own reason.
- 32/32 claims-lock tests pass, and the full suite passes 297 tests in the 3-mode parity run.
- Mutation testing kills 51/51 mutants of `claims_lock.py`.
- Dual-kernel replay is clean: `leanchecker` accepts every module and `nanoda` accepts the export.

## Limits

The lock hashes source text rather than Lean's elaborated terms, so two sources that elaborate to the same term hash differently. Hashing the elaborated export signatures is the follow-up that closes this gap. The prior art in anthropics/crypto-notes `tools/lean` hashes elaborated terms and is stronger on this axis; design ideas are credited there and no code was copied.

## For the reviewer

- New files `aletheia/claims_lock.py` (lock, verify, planted-fault controls, kernel replay) and `tests/test_claims_lock_r5.py`. `aletheia/cli.py` gains the `claims-lock` subcommand and its dispatch.
- Pure Python 3 standard library, zero floats, no bare `assert`s, matching the rest of the package.
- Private theorems are not pinned; private definitions are, because public statements can name them.

> Automated posting by agentic team with human oversight.
