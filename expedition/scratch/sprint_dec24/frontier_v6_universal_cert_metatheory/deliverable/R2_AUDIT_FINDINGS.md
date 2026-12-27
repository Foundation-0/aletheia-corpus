# Audit of the three certificate bundles

All three bundles pass two separate mathematical checks. The audit found a control limit error in the first verifier and additional cases where the accepted input language was broader than the proof. The fixes leave the three shipped certificates byte identical. The corrected inverter gain remains at least 10.2%.

## What was counted

| Model | Obligations | Tubes | Steps | Face tests | Archived edits | New edits |
|---|---:|---:|---:|---:|---:|---:|
| Reactor | 80 | 48 | 2,211 | 13,266 | 17 | 16 |
| Inverter | 122 | 98 | 7,847 | 62,776 | 18 | 16 |
| Lake | 62 | 25 | 1,070 | 6,420 | 17 | 16 |
| Total | 264 | 171 | 11,128 | 82,462 | 52 | 48 |

Each model has six common obligations covering structure, invariance, nominal performance, the simplified screen and the two bracket witnesses. Add one per swept interval, one per performance cell and 44 for the two ceilings. A cell contains two tubes. Each ceiling has 20 segment endpoint tests, one initial value test and one terminal test.

The compiler and first verifier use the same equations but different proof algorithms. The additional verifier was written for this audit after inspection of both. It reads JSON directly and imports only the Python standard library. This is independent implementation with knowledge of the format. Shared assumptions about the models can still be wrong.

## Repairs and regressions

1. The original control test compared an outer enclosure with outward rounded limits. Reducing the maximum allowed input to the constant law minus 2^-150 reproduced a false acceptance on each bracket safety tube. All three now fail at tick zero. This test isolates one obligation. It does not allege a violation in a shipped bundle.

2. The older verifier checked ordering at nodes. It now checks Bernstein coefficients of upper minus lower on every step, including the reward. A test raises a lower face by a multiple of z(1-z), preserving both endpoints. The compiler checks the final proposed curves after adjusting its slack.

3. The first verifier rounded each slope fee down and used a fixed error budget. With many nonzero offsets that budget need not cover every rounding loss. It now rounds each coefficient towards a larger fee. The additional verifier accumulates the fees over a common integer denominator. Neither method gives the reward row a free input.

4. The general parser could confuse integer substitutions with variable indices in the ceiling normal form. Variable references now have a separate type. The verifiers check the original formulas on the free input box before cancellation can remove an undefined quotient. A basis may contain only state monomials.

5. The older format check allowed orders beyond the verifier's Taylor model. Both checks now require degree five. Duplicate object keys, circular expressions in use, ambiguous names, reversed intervals, degenerate parameter boxes and laws with unexpected keys are rejected. Initial conditions can use parameters alone. Guards cannot read latch values.

6. Both checks require positive lower bounds on the baseline before reporting a relative gain. They verify the nominal point lies inside the box used to prove state invariance. For a sweep, a sorted list of intervals must have strictly positive lengths and exactly matching endpoints.

### The slope audit

A state is exempt only on its own face and only with the correct endpoint. For a lower face, a low corner pays for a negative partial and a high corner pays for a positive partial. Reverse these rules for an upper face. In particular, the first parameter has the same column number as the reward row. It never inherits a state exemption.

There are 414,880 input tests after excluding the fixed coordinates, with 376 explicit offsets. Reversing a parameter corner and reversing a nonzero reward derivative both failed in all three models. Inverter's reward depends on line reactance. Omitting that slope had produced the earlier 14.5% estimate. The verified fractional gain is 1687/16384.

## Independent numerical checks

Every bound uses integers or fractions. The audit represents interval endpoints as integer numerators over 2^90 times 5^8 times 3^3. It evaluates rational constants outward. It takes all four endpoint products, rejects divisors containing zero and includes zero for positive even powers of an interval spanning zero. The zeroth power is one.

For real or imaginary arguments x with |x| <= 8, the audit evaluates the degree 28 Taylor polynomial for exp(x/32) or exp(ix/32) by interval Horner arithmetic. The remainder is at most 2/(4^29 times 29!), less than one grid unit. Five interval squarings recover the desired value. The imaginary calculation gives sine and cosine.

For an interval, a derivative sign can be proved from either endpoint using the unit Lipschitz bound, or from both on their respective halves. Otherwise the audit pads the linear interpolant by width squared divided by eight and intersects with [-1,1]. This avoids depending on any stored approximation to pi.

The compiler and first verifier use separate series and tests for extrema. Their trigonometric recurrences now divide the exact signed product in one operation. The rounding loss per recurrence is below one working unit. For |x| <= 8, subsequent terms amplify a loss by at most exp(8). The iteration cap and guard bits cover the sum and the decreasing tail.

For the compiler's positive exponential, halving gives a small argument, the remaining Taylor tail is bounded geometrically and interval squaring undoes the scaling. Negative arguments use reciprocal bounds. The first verifier splits off the integer part. A floor in the fractional series loses under one working unit, with cumulative amplification below three per loss.

The additional verifier accumulates interval partials backwards from each output. It encloses each corner curve by a degree 12 polynomial with a uniform error. Products charge discarded coefficients in absolute value. A proposed quotient q pays the full residual of numerator minus denominator times q, divided by a positive lower bound for the absolute denominator.

For compositions the audit expands in the nonconstant input around its constant coefficient. If its absolute variation is bounded by r, the trigonometric tail is at most r^13/13!. For the exponential it multiplies this by three times an upper bound at the centre, requiring r <= 1. Polynomial rounding errors are charged separately at every operation.

The first verifier uses a degree six model with residual bounds from the differential equations of exponential and rotation. Both implementations scale rates by the physical step duration. The audit tests every Bernstein coefficient of each signed margin after subtracting the error. Failure to show strict positivity rejects the proposal.

The arithmetic harness ran 769 exact checks. It compared point enclosures with longer Taylor series, tested the extrema within eight radians, exercised signed divisors and zero crossings and checked powers zero through six. These finite tests complement the mathematical arguments.

## Timing, coverage and reward

Off applies on a half-open step. It may end exactly at a possible switching time. On requires a definite witness no later than the start minus the delay. Unknown tests the whole interval [0,1]. The new timing edits move the earliest justified on time exactly 2^-40 of one tick beyond the claimed start, including in the example originally having zero delay.

The first verifier checks disjoint interiors and total volume. The new one builds the common coordinate refinement. Every elementary closed box must lie in exactly one original cell. Both check the two safe laws and the reward comparison on that same cell. The full parameter boxes have no missing region.

The separate threshold sweeps cover these intervals with all other parameters nominal.

| Model | Safe sweep | Failing sweep |
|---|---|---|
| Reactor | [3791/4096, 1] | [3/4, 26745/32768] |
| Inverter | [1/2, 519/1024] | [4709/8192, 7/10] |
| Lake | [1/10, 1453/10240] | [91/640, 1/4] |

The control ceiling uses inputs free to vary throughout their box. Both verifiers check initial conditions, each invariant face, both endpoints of every affine time segment, price signs and the terminal inequality. The audit bounds the unexpanded residual with interval gradients and subdivision. It treats an input as affine only when the expression structure proves this.

A zero-delay latch permits the extra nonnegative term (latch - 1) times the guard. The delayed models have no such term. A controller's certified share of a nominal ceiling does not measure the optimality gap exactly. The ceiling can be loose.

## Mutation evidence

The archived file contains labels and rejection records. The audit recreates all 52 edits independently. Their canonical edited inputs matched the original generator in a separate comparison. Each edit gets new digests. The decimal test submits the literal 3.5 to the parser. Each trial checks the affected obligation and requires the expected class of rejection.

The 16 additional edits per model cover a one-unit lower shift, a wrong self corner, an unpaid parameter, a reward corner, an invalid initial reward, an interior inversion, an extra tick, an early latch and an equal-volume overlap.

The remaining seven edits remove a sweep endpoint, lower the terminal constant, open a gap of 2^-150 at a corner, use a Boolean tick count, lower a control limit by 2^-150, insert a switch in the basis and change the polynomial degree.

All 100 edits were rejected. The archive retains the original 52 cases. Its updated diagnostics reflect earlier detection of a width defect and direct validation of the numeric ceiling. The extra cases run in memory on every replay.

## Reproduction

On Python 3.14.8 the final runs each passed 14 checks. The ordinary isolated run took 26 seconds, the optimised run took 26 seconds and the run treating warnings as errors took 29 seconds. All five Python sources passed an AST scan for bare assertions.

An earlier run under load took 104 seconds and failed only the 60 second time check. The compiler now overlaps independent searches on larger worker pools. The first verifier keeps coordinates with proven slope signs fixed at maximising endpoints when it subdivides a box. The time limit is unchanged. Timings depend on available CPU capacity.

## Formal boundary

The [proof guide](THEOREM_AND_LEAN_BLUEPRINT.md) maps the checks to 25 Lean theorems, including all six original real-valued statements. The proof file uses pinned Mathlib imports. No proof holes or project axioms remain. Every declaration marked as a theorem has an axiom report. Fresh kernel replay also checks the imported declarations.

The project uses Lean 4.34.1 with Mathlib at the revision in the Lake manifest. The default system toolchain was 4.37.1. The six original signatures are unchanged. The [replay output](lean/replay.txt) records the axiom dependencies and kernel result. The only dependencies reported are propext, Classical.choice and Quot.sound.

The Lean results cover conditional implications. The analytic hypotheses include existence of the motion, continuity where used, the integral identities and state membership for the reward comparison. The Python parsers, interval algorithms, projection argument for state membership and translation of these particular bundles into the hypotheses are outside the kernel.

For rotation, the independent short tube ends at half-width 390625/1048576. At time 4 eight half-unit growth bounds give a necessary width sum of at least 6561/1024, exceeding the cap of 4. This excludes a single simultaneous face certificate. A box merely containing the true reachable states can remain small forever.

N0 names the underlying established mathematics. N1 names the specific certificate format, checks and three comparisons here. No priority claim or empirical validation follows from these tests.
