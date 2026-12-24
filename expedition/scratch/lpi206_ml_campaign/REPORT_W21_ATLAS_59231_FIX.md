# atlas-lean #59231 fix report (main fixer, Claude Opus 5.5)

**Nothing pushed.** `origin/feat/erdos-367-935-393-from-abc` is still at `c2b547eb572f`. The fix is only on the local branch of that
name in `atlas-wt-59231`. The pre-rebase head is backed up as `backup/59231-pre-rebase-c2b547eb`.

## SHAs
- Base `upstream/main`: `696b1189bef69016b9ea711fa068979f635f58c8`
- New local HEAD: `7bc72f6ffac3500dcf1d1fb6edf0a72a06337150`
- Four commits, author and committer Ahraz Arifuddin:
  - `af395b24c63f` Prove Erdős powerful-block and factorial-width results from abc
  - `54020b2149fa` Share the abc hypothesis and full-part API
  - `90c38a8786dd` Link the shared abc statements to their bibliography entries
  - `7bc72f6ffac3` Credit sources in the docstrings (new)
- Cause of CONFLICTING: upstream split `docs/references.bib` into `graph/references/<key>.bib`. I resolved it by writing
  `chan2023powerful.bib` and `granville2002abc.bib` with `fragments.py new bib` (same content). No conflict markers or stray files.

## Changed files (9 files, +1287/-52)
- `graph/references/{chan2023powerful,granville2002abc}.bib`; no generated graph files.
- `library/MathlibExt/NumberTheory/{AbcConjecture,AbcGap,ErdosFactorialWidthFromAbc,ErdosPowerfulBlocksFromAbc,KFull}.lean`
- `library/tests/MathlibExtTest/NumberTheory/{ErdosFactorialWidthFromAbc,ErdosPowerfulBlocksFromAbc}.lean`

## Shared abc module
`library/MathlibExt/NumberTheory/AbcConjecture.lean`, SHA-256
`d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599`. Byte-identical in the 59229, 59231 and 59233 worktrees,
checked on HEAD. I did not edit it.

## Review items (zibo-yang)
1. Powerful-part API:
   - `powerfulPart := kFullPart 2`, keeping the squareful names and docstrings.
   - Blocks use `Nat.ascFactorial`; there is no public `blockProduct`.
   - The bridge is documented: the theorems assume `AbcConjecture`, the signed form with a constant, which states what
     `WantedExt`'s `abc_conjecture` states (never imported). FC's finite-exception form is equivalent by `abcConjecture_iff_finite`.
2. Graph metadata and credit:
   - The draft gives `Graph: new` plus 4 `Place:` lines. AbcConjecture and AbcGap go under higher-degree-equations, the blocks
     under powerful-and-power-free-numbers, and the factorial widths under binomial-coefficients.
   - FC is pinned at `052e4108`. Docstrings separate adapted statements from the proofs written here.
   - Credits to van Doorn, de Weger–van de Woestijne and Luca are marked "(not read; unverified)".
3. Quantifiers and boundaries were already done in `6907b5ff`/`c2b547eb` and survived the rebase: thresholds depend on block length
   and exponent slack, width divergence assumes abc, finiteness is per fibre, and tests cover full exponents, shared primes and n = 0, 1.

## Verification
- `lake build`: the 5 modules, 3 tests and 14 KFull importers build with RC 0; the touched modules, rebuilt on HEAD, have 0 warnings
  (only pre-existing long-line warnings remain, in 3 WantedExt files this PR does not touch).
- `#print axioms` on 14 declarations: only `propext`, `Classical.choice` and `Quot.sound`. No sorry, admit, axiom or native_decide.
- `scripts/check.sh preflight`: RC 0 on `9d2a3662`. HEAD differs from it only by one docstring rewrap.
- `check_quoted_passages --base upstream/main`: ok. `fragments.py check`: 0 problems. Copyright: ok. Public references: 0 findings.
- Not run: `scripts/check.sh build` (all libraries). CI runs it.

## Draft
`pr_reviews/DRAFT_ATLAS_59231_REPLY.md`. The apros gate with `--dupes` gives PASS: 0 failures and 3 A8 length warnings. The draft has 0 em
dashes, no mention of the CLA, no `/home/` paths and no internal IDs.

## Siblings (59229 and 59233)
- Use the same AbcConjecture `Place:` line (higher-degree-equations | abc conjecture) and a byte-identical
  `graph/references/granville2002abc.bib`; rebase the others after the first merges. I did not touch either sibling worktree.

## Environment notes
- The `/tmp` quota is exhausted (EDQUOT). I wrote all output under `scratch/w21_59231_out/` and deleted nothing.
- About 13 GB of `tmp_pack_*` files (`2zCq6E`, `kK7ePb`, `wNGCnE`) are in `atlas-lean-work/.git/objects/pack`, left by killed fetches.
  I did not delete them; they can be removed when no fetch is running.
