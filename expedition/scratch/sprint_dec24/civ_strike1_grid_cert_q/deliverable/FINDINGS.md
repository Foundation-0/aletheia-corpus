# Grid-Cert-Q findings

## Audit and repairs

* Enforced ordered balls, positive divisors and inverse domains, strict pairing, valid tube shapes and centred errors.
* Kept the sharp worst-case +2 product padding and verified all Taylor tails. Bounded excessive angle doubling.
* Checked knot order, controller budgets, zero deadbands and reserves. Fixed the left primitive and Soft domain and square bounds.
* Validated network signs, dimensions, references, bus indices and trips. Rejected zero complex divisors and Kron pivots.
* Restored three unused bus indices by splitting aggregate reactances into explicit series branches.
* Made steps and width tests exact, rounded serialized boxes outward and replaced the sensitivity padding trick with a ceiling.
* Certified the inverse norm before reorientation and recentering. Rejected lost segment parameters, invalid windows and failed merged inclusions.
* Replaced floating capture with exact projected membership. Guarded unsupported searches and separated proposal generation from verification.
* AUDIT_R1_ENGINE.md gives the detailed bounds, edge cases and fixes.

## Certified results

* Droop CCT lies in (111/1000,14/125] s. The redesign lies in (93/500,187/1000] s. Both brackets are 1 ms wide.
* At Imax = 6/5 the guaranteed CCT gain exceeds 925/14 percent (66.07%). The safe-endpoint ratio is 62/37.
* Extra damping outside 2 rad/s and an angle reserve of 8/25 strictly enlarge the certified terminal region, including a neighborhood of (2,0).
* Both local spectra are -2 +/- i sqrt(40 sqrt(21) - 4) per second. The imaginary magnitude is about 13.390408.
* A 112 ms fault causes a full droop slip by 189/125 s from inception. The 187 ms redesigned case slips by 1567/1000 s.
* Four and nine buses each use three GFMs, five states, 12 fault steps and 40 post-fault steps. Individual replay took 0.316 and 0.343 s.
* Both cover every clearing time in [0,3/50] s, with pairwise angles below 3/2 rad, absolute speeds below 8 rad/s and real parts below -4 per second.
* These are idealized fixed-parameter models. Network upper CCT bounds, subsequent faults and hardware validation remain open.

## Execution

* CPU-only full run took 10.588 s including 1.351 s generation. The isolated checker accepted 6/6 certificates and 645 steps.
* Mutations killed 32/32 with zero false accepts or crashes. A separate missing-file test returned EXEC_ERROR.
* All three R4 outputs were byte-identical, including the final newline. The stdout SHA-256 is
  `4445e05dca83054a3e8e94f6387feec5ec64115cdf69157efe1e87bbf4abcc38`.
* SHA256SUMS covers 16 files excluding itself. No bytecode caches remain.
