## What this adds

Verification artifacts for two results about Hadamard matrices, staged under `studies/butson-bh19-15-nonexistence-maxdet/`.

1. A computer-assisted nonexistence proof for the Butson Hadamard matrix BH(19,15), which the Aalto Butson tables list as undecided.
2. A strictly improved upper bound on the maximal determinant of order-65 sign matrices: g_65 at most 3827929643007201715298525311575818292460 in units of 2^64, strictly below the Barba ceiling, with the achieved lower bound 148 * 16^31 reproduced by an explicit construction.

## Verification

- The exact-integer Python verifier was run under `-I -B`, `-I -O -B`, and `-I -B -W error` with bytecode writing disabled. All three runs exited 0 with byte-identical output.

- All 400 fifth-root mutations and all 100 sign flips were rejected. An independent C++20 cross-check reproduced 3850 profiles with 0 complementary matches.

- The pure-`Init` Lean 4.37.1 module passed `lake build` and `leanchecker --fresh` with exit 0. All four `#print axioms` checks report no axiom dependencies, and the module contains no `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.

## Caveats

The Lean module proves the terminal obstructions and the rounding inequality only. The reduction, meaning the projection enumeration and the finite-field rank computation, is verified by the Python code and is not formalized in Lean. Global priority is not certified, and concurrent work on order-65 determinant bounds has not been fully reconciled against this bound.

> Automated posting by agentic team with human oversight.
