# Solver reflection: half-filled 2D Hubbard at U = 8, n = 1

Internal note. What worked, what failed, and what the next certificate
should do differently. All figures come from the artifacts listed in
FORENSIC_TIMELINE.md.

## What worked

- The particle-hole reduction in the moment builder was the single largest
  speedup: the b80 family went from 24 s to 4 s at the same value. Any
  future search at fixed density should build the PH-reduced moments first.

- The neutral spin-triplet sector carried the gain from -0.570395 to
  -0.564159 on the f3 base. Charged one-fermion strings alone plateaued
  around -0.558; triplets and dressed bonds are where the remaining
  improvements lived.

- Pruning a large floating-point pool (r2, -0.553769) down to a kernel-sized
  family (130 + 37 orbits) lost only 0.0012. Solve big, prune hard, then
  re-solve exactly.

- Generating the Lean segments from the same certificate data that the
  Python verifier reads kept the two implementations in lockstep; the
  generator reproduced the exact bound to the last digit on the first full
  build.

## What failed

- Stationarity rows <[H,X]> = 0 with two- and three-pair X added only
  +0.0011 and were dropped. Do not spend search budget there again at this
  density.

- The literal left-product triplet E(D) c+_i sigma^a c_j is wrong for this
  certificate. The dressing must sit between the marked pair, as
  c+_{i a} E(D) c_{j b}. Sixteen seeds per file are affected; the density
  coefficient shifts by 381958409896024294872000 (A) and the cancellation
  breaks. Any future generator must emit the sandwiched form and the
  verifier must test the ordering explicitly.

- The primary verifier compares against a hardcoded claim constant. Running
  it on witness B fails with "above the claim by 0.001194988952450" even
  though the reconstruction is correct. The claim should be read from a
  field keyed by the file digest, or passed as an argument, before the next
  certificate ships.

- Three-site spin strings and diagonal dressed bonds added only 0.0003 to
  0.0005 each. Diminishing returns; not worth the kernel size.

## Open items

- Witness B (-0.553795191452054757) has no generated Lean proof yet. The
  generator pipeline exists; the 150 + 39 orbit family needs a segment
  budget check before the kernel build is attempted.

- The remainder allowance uses |<E(D)>| <= 2^p. A tighter per-orbit bound
  from the density constraint (0 <= <n_up n_down> <= 1 at n = 1) is already
  partially exploited in the independent verifier's physical_gain; pushing
  it into the primary certificate is the most obvious next gain.
