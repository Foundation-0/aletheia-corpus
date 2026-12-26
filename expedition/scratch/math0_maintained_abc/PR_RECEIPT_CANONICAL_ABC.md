# PR receipt — canonical studies/abc-improved

- PR: https://github.com/Foundation-0/math0/pull/199 (OPEN, base `main`)
- Branch `feat/canonical-abc-improved`, commit `cf04df1db9ca0b7366fb674a7a3a9ae52e796c8c` (28 files; commit message verified free of AI/model/CLI trailers)
- Consolidates #190 + #196; pins `lsernau/abc-lean@6b1a33c`; Apache-2.0 `LICENSE` + `NOTICE` attribution verified (upstream commit, Alpöge et al. release, Formal Conjectures authors)

## Verification (from VERIFY_OUTPUT.txt; no recompile performed — no actual failure present)
- `leanchecker -v` on `leanprover/lean4:v4.36.0`: 17/17 theorem-bearing modules PASS (10 `AbcImproved.*` incl. `Comparison`, 3 `Effective.*`, 4 `Consequences.*`); root `AbcImproved.lean` is a pure import/export facade.
- Caveat carried from receipts: Section 2's pre-split `leanchecker -v AbcImproved` segfaulted (rc=139, namespace-prefix multi-module replay); resolved by splitting out `Comparison.lean` (Section 7). The post-split facade was not separately leanchecker-run.
- `#print axioms`: every checked theorem depends only on `[propext, Classical.choice, Quot.sound]`. Section 4b had 5 script-side `unknownIdentifier` errors (`Erdos367.erdos_367`, `Erdos936.erdos_936`, `block_pos`/`block_le`/`block_bound` name mismatches in the check script) — not module failures.
- Forbidden token scan: ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- Python 3x R4: both scripts PASS under `-I -B`, `-I -O -B`, `-I -B -W error`; ZERO_BARE_ASSERTS.

## Leak & artifact scan (final tree, committed diff, commit message, PR body)
- ZERO `/home` paths, internal tracking IDs, and AI model/CLI/vendor names everywhere.
- One sanctioned match: `NOTICE:10` cites the exact upstream URL `https://math.mit.edu/~drew/alpoge-anon-claude/` (Alpöge et al. release attribution); kept verbatim as factual upstream attribution — the flagged word occurs only inside that public URL path.
- Build artifacts: `.lake/` and `/tmp/abc_improved_olean` deleted before commit; committed tree is source/docs/Lake config/scripts only (zero `.olean`/`.ilean`/`.c`/`__pycache__`).

## Housekeeping
- Worktree `/tmp/wt_math0_abc_improved` removed via parent repo `worktree remove` (clean status, no force).

## Open follow-ups for v2 (planned, not started)
- Witt range `2^35` → `2^k` (small k); auxiliary polynomial sharpening (`Count.lean` two-centre parameters); further effective Diophantine consequences on the sharpened constant; ambition `exp(2^(2^(O(n))))` → `exp(2^(O(n)))`.
- Receipt hygiene: optionally run `leanchecker -v` once on the post-split facade for a full 18/18, and re-run `#print axioms` with corrected names for the 5 script-side mismatches.
