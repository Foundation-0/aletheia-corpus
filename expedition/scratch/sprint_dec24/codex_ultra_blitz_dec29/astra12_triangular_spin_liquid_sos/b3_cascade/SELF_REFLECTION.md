# Self Reflection

## What worked

The decision to separate the lightweight study (scripts, small artifacts, README, under
2 MB) from the heavy certificate (318 MB on Hugging Face) was the right call. It keeps
the git history clean and lets anyone verify the compact handoff in under a second
without downloading anything large.

The three-mode R4 parity check (byte-identical stdout across `-I -B`, `-I -O -B`,
`-I -B -W error`) caught nothing this time, but it is cheap insurance against
interpreter-dependent behaviour that would undermine an exact-arithmetic claim.

The 51-mutation adversarial suite is the strongest part of the verification story. It
demonstrates the verifier actually rejects corrupted input rather than silently
accepting it.

## What could be better

The full certificate replay takes about 90 seconds, which is fine for a one-time check
but slow for iterative development. A faster subset mode for debugging would help.

The README went through several rounds of paragraph-length warnings from the prose gate.
Writing shorter paragraphs from the start would save revision cycles.

## Open questions

The concavity envelope is piecewise linear with three segments. Whether a finer
certification at more coupling values would tighten the envelope meaningfully is worth
exploring. The current four points may already capture most of the achievable bound.

Whether the integer Cholesky approach extends to larger clusters or other lattices
(kagome, for instance) without a proportional increase in certificate size is an open
technical question.