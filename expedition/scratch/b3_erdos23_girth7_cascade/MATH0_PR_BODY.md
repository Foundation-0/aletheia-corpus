# Add exact girth-9 bipartization certificates and future-back unlocks

## Summary

Three self-contained studies and one synthesis note.

- `studies/erdos23-odd-girth-9-and-stability`: exact certificates that odd girth at least 9 gives `D_2 <= N^2/81`, sharp on balanced `C_9` blow-ups, with the stability and equality statements. Erdos Problem 23 stays open.

- `studies/posdiff-small-n-exact-r2`: exact values `h(1..10) = 1, 2, 3, 4, 5, 6, 6, 7, 8, 8` for positive-part difference sets, and the Band Theorem.

- `studies/nonsplit-brouwer-k3-r3-multihub`: non-split Brouwer rank three, `gap_3 >= 1/200`, and `1/6` when the maximum degree is at least 39.

- `docs/FUTURE_BACK_UNLOCKS_ODD_GIRTH_AND_PINGPONG.md`: status-tagged synthesis.

## Verification

Each verifier exits 0 with identical standard output under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The odd girth script also passes `--check-only` and `--self-test`.

 Every markdown file passes the prose gate with duplicates checked (0 failures, 0 warnings).

No bare asserts, no float literals, no host paths. Not Lean kernel-checked beyond what each README states.
