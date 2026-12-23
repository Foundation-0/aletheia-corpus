# Strike A summary

**In plain words:** a proof checker does not notice when a theorem's statement is quietly weakened. The new
`aletheia claims-lock` records what each statement says and refuses if one changes. To show that it works, it
breaks a copy of the project in four ways and must catch all four. It did. It shows that statements have not
changed, not that they were the right ones.

**For agents**
- Branch `feat/claims-lock-and-planted-faults`, not pushed: `e7fbbec9b517` (feature), `26f3c71f061d` (extra test).
- `definition` (read only, unchanged): 256 entries in 7 files; `generate` RC=0, `verify` RC=0.
- Planted faults 4/4 `FAILS_AS_EXPECTED`: sorry, custom axiom, tampered conclusion, all-zero Unit stub.
- Tests: 32/32 claims-lock and 297 full suite, in each of the 3 R4 modes. Mutants killed: 51/51. Bare asserts: 0.
- Real Lean, on a copy: 246 declarations within the 3 standard axioms; leanchecker and nanoda both accept.
- Lockfile SHA-256: `bcd15be95a4f6cf827d40913c34777947c6af5abbe9757e4e89235c62eb1d00c`
- Lock root: `5ead0fb92ae463d40d9c7d5d51fc4ec2bd9f20e60312bcc480b9f7d5015b5446`
- `claims_lock.py`: `40697687407bb963eedd9369a30685c1291f34930c84060cc5b3a882e12da728`
- Limits: hashes source text, not elaborated terms; the Unit-stub check is a heuristic; `N0` novelty.
- Other uncommitted work left unstaged. `/tmp/cn_tools_a` removed; `/tmp/strike_a_work` kept (WIP backup).
