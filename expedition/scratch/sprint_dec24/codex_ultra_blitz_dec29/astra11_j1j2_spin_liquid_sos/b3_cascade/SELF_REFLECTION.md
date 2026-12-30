# Self-Reflection: J1-J2 Square-Lattice Exact Bounds Cascade

## What worked

The decision to separate the lightweight study (verifiers, metadata, recorded runs, about
364 KB) from the heavy certificate payload (269 MB on Hugging Face) kept the physics0 PR
reviewable. A reviewer can read every line of the verification path in the PR and fetch
the binaries only if they want to replay the full check.

This matches the pattern set by the earlier kagome study and should be the default for
any future certificate too large for git.

The three-mode replay discipline (`-I -B`, `-I -O -B`, `-I -B -W error`) caught nothing
new this time but costs almost nothing and makes the recorded runs meaningful. The
mutation suite (51 of 51 rejected) is the stronger guarantee: it tests that the verifier
actually looks at the data rather than rubber-stamping it.

The apros prose gate ran on every external-facing file before posting and again on the
live PR body after posting. Running it on the live body (not just the staged file) is the
step that matters, because the staged file proves nothing about what GitHub actually
rendered.

## What did not work well

The first README draft had two paragraphs over the 420-character warning threshold. Both
were fixed by splitting, but the better habit is to write shorter paragraphs from the
start. The gate is a floor, not a target.

The HF tree API pagination required a `Link` header parse that was not obvious from the
endpoint documentation. The first attempt with `limit=1000` returned HTTP 400. The
working approach pages at `limit=100` and follows the `rel="next"` cursor. This cost one
extra turn.

The local `SHA256SUMS` has 339 entries but the remote tree reports 342 entries. The
difference is `.gitattributes` (HF auto-metadata), the `SHA256SUMS` file itself (not
self-listed), and one directory entry. Reconciling this took a careful diff. Future
receipts should state the counting convention explicitly: 340 real files = 339 in
SHA256SUMS + SHA256SUMS itself, excluding `.gitattributes` and directory entries.

## What is still open

The g = 3/5 endpoint (-0.528073173998) is weaker than the numerical SDP value (-0.505984)
at that point. Closing that gap would need a larger cluster or a different proof
strategy at high frustration. The 6x6 obstruction is exact and confirmed by the verifier,
but it bounds only this comparison method, not the bulk energy.

The compact 8-spin handoff (e0 >= -63/100 at g = 1/2, L >= 4) is prepared for
proof-assistant formalisation but not formalised. That is the natural next step for
anyone who wants a kernel-checked result from this line of work.

The main bounds rest on exact rational arithmetic plus a written transfer argument. No
proof assistant has checked them. That gap is stated in every external document and
should stay stated until it is closed.
