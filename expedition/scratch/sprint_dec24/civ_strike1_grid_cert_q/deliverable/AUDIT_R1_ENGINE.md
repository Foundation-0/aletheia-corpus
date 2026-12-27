# Audit of the original dyadic engine

## Boundary of trust

The original file mixed validated enclosures with candidate searches. None of the old
`build_*` dictionaries is a verification verdict. The released generator uses
`Dyn.compile`, ball series and Picard prediction to emit transparent boxes with an
explicit endpoint after every step. This avoids replaying a floating basis choice.
The independent checker also proves the equilibrium, terminal and escape claims.
All claims concern the model equations in THEOREMS.md.

## Scalar primitives

Write Q = 2^72. A pair (m,r) represents [(m-r)/Q,(m+r)/Q] with r nonnegative.
The arithmetic kernels assume such pairs. Constructors and set operations must
supply them. All integer shifts are floors, including on negative inputs.

* `ball` floors the left endpoint and ceilings the right, then takes an integer
  midpoint and the larger distance. The upper end can widen the lower by one
  unit. Reversed endpoints previously made nonsense input look valid. They now fail.
  `fr`, `badd`, `bneg`, `bsup` and absolute value bounds introduce no rounding.
* `bmul` uses centre floor(mn/Q) and radial numerator
  R = |m|s + |n|r + rs. The product differs from its rounded centre by less than
  floor(R/Q)+2 in stored units. Two units are necessary in the worst case for this
  rule. For (1,1) times (Q-1,0) the rounded centre and floored radius both vanish,
  yet the largest product is 2-2/Q units. Signs and arbitrary integer size do
  not affect the proof. `bdot` accumulates all numerators before that one rounding.
  Strict pairing now rejects mismatched lengths instead of dropping terms.
* `bdivint` uses the same two-floor bound. Both integer division routines now
  require a positive integer. `binv_pos` reverses reciprocal endpoints using exact
  fractions. It previously failed to exclude negative or zero-crossing domains.
  Positive ordered endpoints and valid machine ranges are now required.
* `_sincos_point` divides the exact argument by 2^k to magnitude below 1/4,
  with one unit enclosing discarded bits. Recurrences enclose each signed term.
  Both last included terms are below 16 units in magnitude at exit. The alternating
  remainder is bounded by the next term, hence by 16 units. Double-angle updates
  use the old sine in both expressions. Repeated squaring of a uselessly wide ball
  could exhaust resources for huge phases. The new fallback returns [-1,1] for
  both functions when reduction exceeds precision or doubling loses resolution.
  `bsincos` adds |derivative|r+r^2/2 with upward rounding. Capping variation at 2
  is valid for both functions. Wide inputs may also use [-1,1] directly.

## Polynomial and differential recurrences

* `tdot` encloses the full degree 4, 5 and 6 convolution tails on |s| <= 1.
  The remaining product error is bounded by the two coefficient one-norms
  times the opposite radii plus the radius product. Four floored coefficients
  and one floored radius cost at most five units. `tball` is constant-model
  lifting. `tdiv` uses the same five-unit budget. `tadd`, `tneg` and
  `tspread` are exact bounds. Pair lengths are checked.
* `tsincos` expands about the constant coefficient. The cubic sine is also its
  degree-four Taylor polynomial, giving error R^5/120. The quadratic cosine is
  also its degree-three polynomial, giving R^4/24. R includes model uncertainty.
  Rounding in the powers and final divisions is upward. No missing tail was found.
* `Smooth.phases` uses forms with signs +/-1 and a separate optional scalar.
  `field` omits the defect by design. `series` and `series_poly` differentiate
  sine and cosine by convolution of phase derivative and rotated coefficients.
  The scaled state recurrence divides by k+1 after multiplying by h. `variation`
  uses the product of the phase sensitivity and this rotation. Affine constants
  enter only order zero. These recurrences alone provide no time remainder.
  `advance` adds order 12 on B for the order-11 flow, and order 8 on B and the
  full sensitivity enclosure for order 7. The released box format uses 9 plus 10.

## Nonsmooth laws and networks

* `PWL.affine` centres the residual extrema of a secant. Every possible extremum
  occurs at an endpoint or knot, including nonmonotone laws. Empty, repeated or
  unordered knots and reversed domains now fail. The floating primitive previously
  returned zero left of the first knot even for nonzero slope or intercept. It now
  integrates that branch. Controller builders validate budgets, coalesce a zero
  deadband and handle a zero angle reserve. Soft reserves require a suitable GFM.
* `Soft.mode` relies on U >= 0 and k > 0. Both are now enforced. For
  H(a)=(1-cos a)^2/4 the discrepancy below zero on [-2,0] is largest at the left
  end. Above pi through 5 it is largest at the right end, where it equals 1-H.
  A lower bound on 1-cos must be clipped at zero before squaring. This is now
  explicit even if a wide cosine bound crosses 1. On wider straddling intervals
  the global defect U suffices. The pi bounds follow, for example, by taking
  12 alternating terms and the next-term error in each arctangent in
  pi = 16 atan(1/5) - 4 atan(1/239). The compiled trigonometric form uses
  H = 3/8 - cos(a)/2 + cos(2a)/8. Soft is outside the released certificate grammar.
* With positive B and I the demand u=2B sin(d/2) lies in [a,b]. The three choices
  u, I, -I have clipping errors at most max(0,b-I,-I-a), max(0,I-a), max(0,b+I).
  Multiplication by cos(d/2) cannot enlarge any error. The compiler adds all
  defects before scaling by inverse mass. Negative couplings on this branch and
  invalid caps were unchecked. The engine now checks those signs, coupling
  symmetry, reference compatibility, dimensions and unsupported absolute controls.
* `cmul` and `cdiv` implement exact complex arithmetic. Zero divisors now fail
  explicitly and integer operands retain rational quotients. The Kron stamp has
  series off-diagonal -1/z and charging at both ends. A grounded fault deletes a
  row and column after stamping. The original zero-pivot shortcut could discard a
  coupled algebraic equation. All zero pivots now fail, including unsupported
  cases where pivoting might work. Endpoints and trips are validated, orientation
  is immaterial, and ambiguous parallel trips fail. The old nine-bus data left
  buses 1 through 3 unused. Splitting each aggregate generator reactance into two
  series parts restores them with identical total reactance. The checker solves
  a separate real block system. The power signs follow from V times conjugate I.

## Tubes and terminal claims

* `picard` includes the true defect and the smooth surrogate. Inclusion on a closed
  box plus Lipschitz continuity suffices via iterated Picard contraction. The
  weighted Jacobian norm is for the smooth surrogate only. When hL < 3/5,
  sensitivity minus identity is bounded entrywise by
  hL/(1-hL) times d_i/d_j. The old midpoint trick was conservative. It now uses
  a direct ceiling. The true and surrogate flows differ by at most h times the
  weighted defect norm divided by 1-hL. This avoids differentiating a kink.
  Durations are converted to fractions, invalid steps fail and width tests are exact.
* `TubeSet.hull` projects all columns and cubic terms. New shape and radius checks
  prevent silent omissions. `advance` requires centred errors so the polynomial
  centre and the full line to each perturbed point are inside the starting hull.
  The mean-value enclosure propagates the latter by the flow Jacobian.
* `near_orthogonal` only proposes Q. In scaled coordinates, with
  e = ||I-Q^T Q||_infinity, inverse correction to Q^T z is at most
  e ||Q^T z||_infinity/(1-e). The old code divided without checking e and used a
  heuristic inverse estimate for recentering. It now checks e < 1/2 and every
  |Q_ij| <= 1, giving inverse row norm <= 2N even after undoing the speed scaling.
  The extra radius covers the rounded recentring. `out_box` and step serialization
  round outwards. Former integer truncation was safe only on aligned grids.
* `segment_set` formerly erased incoming cubic dependence. It now rejects a
  parameterized start and checks a Picard self-map on the merged window. The
  binomial substitution ((1+s)/2)^j carries degrees through 9, adds all terms
  above degree 3 and encloses order 10 in magnitude uniformly on the window.
  A nonzero defect forces splitting or failure. Empty windows now fail.
* `captured` formerly used floating coefficients and a heuristic 2% buffer, ignoring
  possible basis radii, error offsets and rounding of the stored proposal. It now
  bounds polynomial and matrix contributions exactly against the serialized
  centre, metric and level. This proves membership only. The independent checker
  proves strict decrease, including the residual at a rounded centre.
* Search routines for linear algebra, modal fits, energy faces, equilibria, traps
  and slips are proposals only. Start and small-signal boxes now round outwards,
  trap search has a stopping guard, energy search excludes unsupported lossy
  networks and the periodic slip option excludes nonperiodic angle control.
  The released proof uses a finite first slip. No numerical optimizer is trusted.
