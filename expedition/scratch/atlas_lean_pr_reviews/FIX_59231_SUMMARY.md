# PR #59231 · Erdős 367, 935 and 393

Local commit `33e89bb0649b8403f6dcaf7eec7216ad4b725d7f` follows `ffeb4b6713` on `feat/erdos-367-935-393-from-abc`. Clean worktree, no push.

## Files

- `library/MathlibExt/NumberTheory/AbcConjecture.lean` matches the frozen bridge byte for byte.
- SHA-256 `d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`
- `docs/references.bib` adds the exact entries for `chan2023powerful` before `charikar2023list` and `granville2002abc` before `grotschel1988geometric`.
- The other six PR files are `AbcGap.lean`, `KFull.lean`, `ErdosPowerfulBlocksFromAbc.lean`, `ErdosFactorialWidthFromAbc.lean` and the two matching Erdős tests. Their only source credits are for pinned code.

## Verification

- Lean and Mathlib 4.36.0 compiled all seven PR modules and the existing `KFull` test without warnings. `leanchecker -v` exited 0 on all eight.
- `#print axioms` covered all 42 public theorems, lemmas and aliases. Seven use only `propext`. The other 35 use `propext`, `Classical.choice` and `Quot.sound`.
- `import_policy.py` passed on 61,734 Lean files and `check_copyright.py --all` on 61,739 files.
- `check_quoted_passages.py --enforce` and `git diff --check` passed against the merge base.
- `check_health.sh` exited 0 with 50 report-only findings in unchanged `WantedExt` modules.
- `check_public_references.py` found nothing across three commits, eight files and the draft metadata. No co-author trailers. Organisation names in Lean are confined to required copyright and source credits.
- The wiki bibliography reader validated 197 keys and URLs. All four paper citations resolved. All 67 docstring tests passed.

## zibo-yang’s review

1. `Nat.kFullPart` preserves the squareful API and full exponents. Blocks use `Nat.ascFactorial`. The shared equivalence supplies positive finite exceptions from signed abc via `habc.finite`.
2. `PR_59231_BODY.md` includes `Graph: new` and four placements, including the shared bridge and separate block and factorial topics. It distinguishes adaptations at Formal Conjectures revision `052e41081fc7cd924311c33dbde51b56b2d6dd40` from the proofs here.
3. The threshold depends on length and exponent slack. Both width results assume abc, and finiteness is per fixed minimum width. Tests cover full exponents, shared primes in 2, 3, 4 and zero width exactly at 0 and 1.
