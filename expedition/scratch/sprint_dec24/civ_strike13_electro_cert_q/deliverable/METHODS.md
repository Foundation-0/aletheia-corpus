# Methods

## Model
Per cm2 of membrane. States: cathode pressure `p`, stack temperature `T`, anode H2 mole fraction `y`. The current `j(t)` is given.

```
tau_p p' = p_set(j) - p                          pressure loop
tau_T T' = Tc + a1 j + a2 j^2 - T                stack heat balance
X(T)     = exp(-Ea/(R T))                        Arrhenius factor
N        = (m/d) [A X(T) (p - y pa) + K (p - pa)]        diffusion plus pressure-driven flow
G        = N [(1 - eta)(1 - y) + eta y/2] - y (j/(4F) + n_purge)
y'       = R T/(pa V) G
```

`pa` is anode pressure (1 bar), `V` gas holdup (1 cm3/cm2), `d` thickness, `m` a permeability multiplier, `eta` the fraction of crossing hydrogen that the recombiner burns, using half a mole of oxygen per mole. The `y` equation is the hydrogen balance of a mixed volume at constant pressure with gas leaving it. Changes of the gas inventory with temperature cancel exactly. The checker proves that the net outflow is positive on every time cell with modelled temperature. Where temperature is an arbitrary signal (certificates 3 and 4) it proves this for the feed only, and rapid cooling is assumed not to draw gas back.

`F` and `R` are the exact SI values. `A = 6.6e-8 mol/(cm s bar)`, `Ea = 21030 J/mol`, `K = 5e-12 mol/(cm s bar)` are representative values for a wet perfluorinated membrane.

## From inequalities to all real times
**Barrier lemma.** Let `y' = f(t, y)` with `f` measurable in `t` and locally Lipschitz in `y`. If `U` is continuous and piecewise smooth, `U(0) >= y(0)` and `U' >= f(t, U)`, then `y <= U` for all `t`. Likewise from below. No time-stepping error enters: `U` is not an approximate solution but a proved bound.

The system is triangular (`j` drives `p` and `T`, which drive `y`), so the lemma is applied to one scalar equation at a time. `G` increases with `p`, `X` and `m/d` whenever `p >= pa` and `0 <= y <= 1/2`, and decreases with `eta` for `y < 2/3`. The checker verifies the range conditions.

**Barriers.** On each time cell the certificate stores degree 6 polynomials for `p`, `T`, `y` in `s = (t - t_k)/h`. The barriers are these plus or minus a constant width: 2^-30 to 2^-26 in the main tubes, wider after the trip in certificate 2. The checker requires exact continuity between cells and shows each differential inequality as "polynomial is nonnegative on [0,1]" by computing its Bernstein coefficients in integers. If all are nonnegative, so is the polynomial.

**Arrhenius factor.** `X(T)` is convex in `T` when `Ea >= 2 R T`. On each cell it is therefore bounded above by a chord and below by a tangent, both linear in `T`, whose end values are rational bounds on the exponential.

**Exponential.** Generator: `[10/10]` and `[11/11]` Pade approximants at `x/8`, then three squarings with outward rounding. From `Q e^x - P = (-1)^n x^(2n+1)/(2n)! * integral over [0,1] of t^n (1-t)^n e^(xt)`, even orders lie below `e^x` and odd orders above (while `Q > 0`). Checker: a different method, the 80-term integer Taylor sum with downward and upward rounding and a tail bounded by the last term.

**After the last cell.** Once `j` is constant, `p` and `T` never exceed the larger of their current bound and their target. If `G <= 0` at that corner for `y = b`, the set `{y <= b}` cannot be left. This gives "for all time".

## The four certificates
1. *Static and linear blindness.* The static claim is proved for every current on the path by splitting it into cells with ratio 1.02. The linearized model about full load satisfies `dy <= y0 (dj/(4F))/lambda`, because the pressure and temperature deviations are not positive and their gains are not negative. The breach comes from the lower barrier. Each crossing window means: upper barrier below the level until the left end, lower barrier at or above it at the right end.
2. *Cliff.* Surviving side: upper barrier below 2%, then the trapping argument. Breaching side: the lower barrier reaches 2% inside a proved window, the circuit opens at that instant (`j = 0`), and a second tube started from every state possible in the window reaches 4%.
3. *Turndown.* The floor is `J(p) = c0 + c1 p`. For fixed `y`, `G` is affine in each of `m`, `1/d`, `eta`, `X`, `p`, so it is enough to check the vertices of the box (with `X` relaxed to start at 0) and the breakpoints in `p`. There the checker shows `y' <= -rho (y - 1.9%)` for all `y` from 1.9% to 4%. For the tracking error `e = p - p_set(j)`, `e <= D + tau s R_max + e(0) exp(-t/tau)`, where `s` is the setpoint slope. It then checks `J(p_set(j) + bound + twice the sensor error) <= j` at the breakpoints, so the floor stays idle. The baseline is not a straw man: at any constant current under 0.594906 with constant 30.5 bar, the worst corner is proved to be driven past 2%.
4. *Grace window.* The box is covered by the upper barrier (hottest permeability, both temperature extremes for the gas inventory). The lower barrier is the worst corner itself, so the windows are tight. Venting earlier gives lower pressure at every time and hence lower `y`; venting later gives higher. Each pair of tubes therefore settles all earlier and all later delays.

## Checker and mutants
The checker holds its own copy of the plants, scenarios, uncertainty box and limits. A certificate for an easier problem is rejected even with hash pins off. A mutant counts as killed only if the rejection names an expected obligation; crashes and unrelated rejections count as failures. Sabotaged engines are the generator with a planted error (dropped aging margin, 1% wrong gas holdup, reversed exponential bounds and so on). For the errors that move the critical values of certificates 2 and 4, those values are searched again so that the forgery is consistent with itself. Controls include certificates that are true but different (other polynomial degree, finer grid, looser claims), which the unpinned checker must accept.

Four guards are reached by no mutant: anode backflow, plant data range, zero division and the pre-failure steady state of certificate 4. They depend only on data already fixed by the statement or on conditions that fail elsewhere first.

The critical values were found by an exact search in the generator. The search is not trusted; each value is proved by the two tubes on either side of it.
