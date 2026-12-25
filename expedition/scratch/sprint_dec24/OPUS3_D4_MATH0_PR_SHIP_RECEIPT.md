# D4 study PR receipt

- Open PR [Foundation-0/math0 PR #328](https://github.com/Foundation-0/math0/pull/328)

- Branch `feat/study-d4-orbit-quotient-schur-bounds` into `main`

- Commit `d0dc6caa0f4d5f86f6182eb691b8fbd4ffa31fb8` based on `88c0af0bbb476a30c146c27de5e6e09dd660ebd9`

- `sha256sum -c SHA256SUMS` exited 0 for all 19 entries. The study carries 20 files including the manifest.

- `verify_apros_gate.py --dupes` exited 0 for the README, proof notes, PR title and PR body. The README and proof notes each had one paragraph-length warning. The published body matched the checked draft byte for byte and passed again with zero warnings.

- All eight Lean modules replayed in separate processes. The axiom audit matched the shipped log and checked 424 declarations, including 165 named theorems.

- All three Python modes exited 0 and matched `certificate.json` byte for byte across 673 checks. The source verification recorded detection of 16 of 16 mutants.

- The study ignore rules include a single exception for `axiom_audit.log`. The clean worktree contains no build cache, Python cache or weights. All checks ran on CPU.
