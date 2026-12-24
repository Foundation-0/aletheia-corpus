import Conjectures.Asides.Xkcd2529Illustration
import Conjectures.Asides.Xkcd2529Offsets
import Conjectures.Asides.Xkcd2529Log
import Conjectures.Asides.Xkcd2529Conditional
import Conjectures.Asides.Xkcd2529Matrix
import Conjectures.Asides.Xkcd2529RateFour
import Conjectures.Asides.Xkcd2529Grouping
import Conjectures.Asides.Xkcd2529Queries

/-! # Marbles on a self-avoiding walk

An aside on the middle question in Randall Munroe's xkcd 2529.
We use the uniform measure on walks of the specified length.
The origin is unmarked. Lines may have any real slope or be vertical.

The matrix law, illustrated count, logarithmic lower bound, upper tails,
limits, grouping estimates and perfect-line rates are unconditional. Spacings
one through four have exact counts for all-perfect walks. The dependency
graph includes proofs of the lattice estimates used in the bounds.
The moment approximation includes a geometric incidence inequality
and uniform error, degree and tuple-count bounds.
A separate quantitative variant states its two extra hypotheses explicitly.
-/
