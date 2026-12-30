# Ship Receipt: Foundation-0/math0 PR #500

- URL: https://github.com/Foundation-0/math0/pull/500
- Branch: feat/nonconvex-gd-hiding-platform-sharp-walls
- Commit: e431540cbd1df2b0b6d198d07e56d5cd96a7a447
- Files: 11

## Python Verifiers (3x R4, byte-identical)

- verify_counter_audit.py: SHA 199e9a61... 52882 checks, rc=0, 0 stderr, 3/3 identical
- verify_hop4_standalone.py: SHA 02ede320... 78113 checks, 50/50 mutations, rc=0, 0 stderr, 3/3 identical
- AST lint: 0 bare asserts, 0 float literals, stdlib-only

## Lean 4.37.1

- lake build: rc=0; -DwarningAsError=true: rc=0; leanchecker --fresh: rc=0
- Audit.lean (26 theorems): rc=0
- Axiom union: {propext, Classical.choice, Quot.sound}
- Zero sorry/admit/axiom/native_decide/unsafe/partial

## apros Gate (--dupes --strict)

- README.md: 0 failures; staged PR body: 0; live PR body: 0
- FORENSIC_TIMELINE.md: 0/0; PALOMAR_ENTRY_DRAFT.md: 0 failures
- ALPHAXIV_DRAFT_OUTLINE.md: 0/0; SELF_REFLECTION.md: 0/0

## Cleanup

Both stage dirs deleted. Fresh-clone verify: SHA256SUMS OK, both verifiers
PASS, 0 .lake dirs, 0 /home/ paths.
