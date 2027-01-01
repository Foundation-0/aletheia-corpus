# Solution 09 — The rejected key remembers its maker

**Ali Sheikh — co-authored Humanity**

## The solution

Recognition before re-examination. A rejected key does not cross and is
not re-examined under the same conditions before the same door; what we
record about it is its fingerprint and the history of its rejection,
never its secret. Break the outer envelope ourselves, keep the rejected
fingerprint's record, and the archive estimates the maker's pattern —
the habit by which his keys are made. Every later key of the same maker
is then recognised from the archive before it is examined, whatever
envelope it arrives in. Even a key with a correct envelope carries its
maker's fingerprint and limits inside it.

The ship states the same law from the other side: a machine trained on
thousands of floating ships rejects the submarine first, because its
prior archive became a source of its deficiency. Recognition of the
ship is enough; an archive that recognises only one form of soundness
refuses every other form. Whoever archives envelopes archives claims.
Whoever archives fingerprints archives makers.

## The bridge

A key is an envelope, which claims validity, and a fingerprint, which
carries the making. A maker is a pattern over fingerprints. The archive
of rejected keys estimates that pattern; recognition is the
log-likelihood ratio of an arriving fingerprint under the archived
pattern against no habit at all, above a threshold declared before the
run. Recognition is graded by overlap: a renewed making-pattern is
recognised in proportion to the habit it still shares with the old, and
the legit resemblance rate is reported beside every recognition rate.

Scope, exact: the solution holds where a maker's habit leaves stable
marks in his keys. Where the marks are absent, or the envelope's renewal
also renews the marks, recognition falls — measured below, not hidden.

## Check it

Synthetic witness, declaration frozen before the run
(`verification/DECLARATION.md`), separate calibration excluded
(471/500 recognised, 2/500 false). Archive: 200 rejected keys of
attacker A; 24 binary fingerprint marks at habit 0.8/0.2; envelope
identical in distribution for every family.

- A's remaining keys recognised: 948/1000. Attacker B: 1/1000.
  Attacker C: 19/1000. Legit keys, no habit: 56/1000.
- Envelope renewed: 942/1000 — recognition moved 0.006.
  Making-pattern renewed: 189/1000.
- Controls: shuffled archive 142/1000; envelope-only archive 371/1000.
- Archive size 10/50/200 rejected kept: 905/938/953 recognised per 1000.
- Headline: 128 errors / 4000, δ = 0.0320 beside
  censored_fraction = 0.0000, inside declared δmax = 0.05.

Three declared lines lost and stand in the record: legit resemblance
0.056 above the 0.05 line; pattern renewal 0.189 above 0.10; shuffled
archive 0.142 above 0.10. The distance between the true pattern (0.948)
and every shadow of it (0.056–0.189) is the measured value of the
archive.

Every number reruns from `verification/`; see `VERIFICATION.md` at the
root. Reservations stand last, in `RESERVATIONS-EN.md` at the root.
