# Axiom deletion in elementary physics

Method: remove one assumption, write what is left as bare operators, then prove what breaks, what survives, and what other dynamics the assumption had been hiding. Anchors `L123` are lines of `lean/AxiomDeletionPhysics.lean`. Entries marked "exact model" are checked in rational arithmetic by `verify_axiom_deletion.py` and are not Lean theorems.

Notation: `J` is skew, `M` is symmetric positive semidefinite, `e` and `s` are the gradients of energy and entropy at one state, and the velocity is `F = J e + M s`.

## 1. Results

| Deleted assumption | What breaks | What survives | Dynamics the assumption was hiding |
|---|---|---|---|
| Force as a primitive (keep only gradient flow `-M grad V`) | Every rotating plane: `A = -M H`, `A A x = -w x`, `w > 0` forces `x = 0` (L393). So the magnetic law `v x b` is unreachable unless `b = 0` (L422) | Static fields cost no power, `g.M g = 0` iff at rest (L374). Zero tangential pull iff the slice normal is parallel to the gradient (L328) | Skew operators: exactly the ones that leave every potential unchanged (L627). The magnetic law is one of them (L973) |
| Degeneracy `M e = 0` | First Law, for some entropy gradient (L699) | Second Law, if `J s = 0` (L687) | Friction with no bath: energy leaks |
| Degeneracy `J s = 0` | Second Law, for some energy gradient (L720) | First Law, if `M e = 0` (L681) | "Reversible" motion that lowers entropy |
| Skew part `J` | Exactly the nonzero motions with `F.e = 0`, `F.s = 0` and `e` not along `s` (L880) | Every velocity that conserves energy and strictly produces entropy (L793) | Friction-only accounts whose mobility diverges at turning points (L896, L1001) |
| Friction `M`, hence the arrow | Monotone entropy. `F` and `-F` are both allowed iff `F` produces none (L905) | Energy, phase-space volume (L463), step-by-step reversibility (exact model) | Permutation-like dynamics: distance to equilibrium constant forever (exact model) |
| Symmetry of the energy | The matching conserved quantity: `(J e).c = 0` iff `(J c).e = 0` (L1670). A pinned pair loses momentum, 7/2 to 3317/1034 in one step (exact model) | Energy | With friction on, a symmetric quantity drifts at rate `c.M s` (L1682) |
| Locality of the update rule | The causal cone, at the first step. Cone for all times iff the rule is local, on any set of sites (L1704) | Total heat in the implicit heat step (exact model) | Instant influence: value 1/1607521 at distance 8 after one step. Second neighbours give a cone of slope 2 |
| Background clock | Any speed-dependent functional as a clock (exact model) | Every rate of degree one gives the same total under all speed-ups (L1078). Newton time is recovered from the path (exact model) | Clocks as quadratic forms that stop exactly on their kernel (L1032, L1198) |
| One-signed interaction | Monotonicity | One reversal scale, with exponent one (L1270, L1238) | Turning points merging with exponent one half, `(x - y)^2 = 1 + 4c` (L1308); a two-sided rounding window that closes at `4Y^3 = 27 a^2 b` (L1317, L1337) |
| Smooth shell | Perimeter and sagitta, by `2/(N^2+1) <= d <= 8/N^2` (L1449) | Three-point curvature, exactly, for any number of points (L1485) | None: the defect is a property of chords, not of curvature |
| Closed orbit | Return in space, if the drift has a component along the orbit normal (L1547), with a sharp minimum separation (L1518, L1533) | Return of the internal phase | Return is a frame property: for two events at different times exactly one frame velocity gives it (L1579) |
| Lossless wave | Uniformity in time: for every loss `g > 0` at least half the energy is gone once `n g >= 1` (L1625, L1639) | The total with its bath (L1648) | Slow loss: `1 - n g <= (1 - g)^n <= 1/(1 + n g)` (L1599) |

### The central theorem

Which velocities can the two-operator structure reach at one state (L825)?

    F is representable  iff  F.e = 0  and  ( F.s > 0,  or  F = 0,  or  ( F.s = 0 and e is not a multiple of s ) )

With friction alone (L793): `F.e = 0 and (F.s > 0 or F = 0)`. The difference between the two lines is the entire job of the skew part. In the damped oscillator, a friction-only mobility must satisfy `(q + g p)^2 <= M11 g p^2` (L1001). At `q = g = 1` this lower bound is 4, 121, 10201 and 1002001 for `p = 1, 1/10, 1/100, 1/1000`.

## 2. Popular claims that did not survive

These were part of the starting hypothesis and are false or too strong as usually stated.

1. **"Gradient flow has no curl."** False when mobility is anisotropic: `M = diag(1,2)`, `V = x y` has antisymmetric part 1 (L578). The true obstruction is a rotating plane, and it needs `M >= 0`: with `M = diag(1,-1)` a gradient law makes a quarter turn (L609).
2. **"Gradient flow cannot preserve volume."** False: `x' = -x, y' = y` does (L551). It is true when the potential is confining, `H >= 0`. Then preserved volume means no motion at all (L498).
3. **"A flat sheet across the gradient feels no pull."** True for an equipotential. A flat sheet over a central field is pulled at every offset except its foot point (L351). The pull does not vanish on an equipotential either: all of it is normal (L363).
4. **"The pair (J, M) is the unique repair."** The class of skew operators is forced (L627), and one operator splits in one way (L644). One velocity does not determine `J` and `M`, and where entropy is strictly produced `J` can be dropped.
5. **"The horizon and heat death are the same degeneracy."** Half true. The hovering clock and the entropy clock both obey "rate zero iff kernel" (L1198). But the full metric at the horizon has determinant -1: the stopped direction is null, not in the kernel (L1105), and a freely falling clock runs at rate one (L1127).
6. **"No entropy production means time has stopped."** False: at a turning point the entropy clock reads zero while momentum changes at rate `-q` (L1048).
7. **"A clock change can supply an arrow."** False: if steps are reversible and entropy change depends only on a reversal-symmetric reading, entropy is constant (L1087).
8. **"Any drift prevents return."** False: a unit orbit carried in its own plane at speed 1 is back after half a turn (L1562).
9. **"The crossover scale is rational."** Not in general: `r^2 = 2` (L1371).

One further separation comes from exact models only. The three-state rings with hop rates (1/4, 1/4) and (1/2, 1/4) relax through the same sequence 2, 1/8, 1/128, ... although the second carries a steady current 1/12 and the first none. Approach to equilibrium does not reveal whether the steady state is driven.

## 3. Why-peel to bedrock

Each answer is asked "why" again until it is a proved statement. Levels: **T1** could it be an artifact of the model or code, **T2** of the representation, **T3** does it flip under a dual or quotient view, **T4** the certificate where the chain stops.

**Force.** Why does a static field need no power? Its power is `g.M g`, zero exactly at rest. Why can equilibrium-seeking not turn? T1: exact sweeps of 2375 planar and 512 spatial pairs found no rotation. T2: basis free, stated through `A A x = -w x`. T3: the dual class, skew operators, turns and does no work. T4: `w z.M z = -(v.M v)` with `z = H x`, `y = M z`, `v = H y`; both sides must vanish, so `x = 0`. The stopping fact is `x.M x = 0` implies `M x = 0` (L244).

**Two laws.** Why does energy hold? `J` is skew and `M e = 0`. Why is that needed? Each law for all gradients is equivalent to its degeneracy (L699, L720). T1: 147 oscillator states exact. T2: velocities, not operators, are classified. T3: reversing `F` keeps the First Law and flips the sign of production. T4: L825 with explicit `J` and `M`.

**Clock.** Why does a clock stop? Its form vanishes on the direction. Why does that mean the kernel? Only because the form is semidefinite. T1: rational lapse chart `(1-u)/(1+u)`. T2: this is where the horizon claim splits, since in horizon-regular coordinates the form is indefinite and nondegenerate. T3: quotient by speed-ups leaves degree-one rates. T4: L265, L1105. Why no arrow from it? Even readings cannot order a pair and its reverse (L1087).

**Scale.** Why does the sign switch once? Multiplying by a positive power leaves `A - B r^(d+1)`, strictly monotone. Why exponent one? The crossing is transversal. Why one half elsewhere? There two crossings merge. T4: L1238, L1308, L1317. For shells, `N^2 d` tends to `pi^2/2 = 4.9348...` in the exact brackets (4.933811 at `N = 64`); the Lean bound uses no trigonometry.

**Orbit and wave.** Why no return? The normal coordinate is linear in time. T3: in the co-moving frame the return is there. T4: L1518 and L1579. Why is the lossless limit singular? Only the product `n g` matters, so the limits in `n` and `g` do not commute. T4: L1599.

**Locality.** Why a finite speed? The rule reads only neighbours, by induction on steps. T3: the converse holds with one step. T4: L1704.

## 4. Novelty, stated plainly

N0: known result, here restated and machine checked. N1: known ingredients in a form or with constants we did not find stated. N2: new result after a serious prior-art check. The check here was three short web searches plus general knowledge, so N1 is provisional and nothing is claimed as N2.

| Result | Class | Nearest known work |
|---|---|---|
| First and second law from the degeneracies | N0 | Metriplectic and GENERIC literature (Morrison; Grmela and Ottinger) |
| One potential: `F = -M g` iff `F.g < 0` or `F = 0` (L744) | N0 | Barta, Chill, Fasangova, *Monatsh. Math.* 166 (2012) 57-72, a stronger statement on manifolds; linear-gradient systems of McLachlan, Quispel, Robidoux (1998, 1999) |
| No rotation in `M H` | N0 | Real spectrum of a semidefinite times a symmetric matrix, textbook linear algebra |
| Confinement, redshifted temperature, conservation from symmetry, causal cone | N0 | Earnshaw; Tolman; Noether; standard cone arguments for local rules |
| Horizon null but nondegenerate, quotient time | N0 | Standard relativity; Jacobi principle |
| Exact reach of `J e + M s` and exact domain of the skew part (L825, L880) | N1 | Combines the two lines above; no direct statement found |
| Mobility blow-up bound at turning points (L896, L1001) | N1 | A Cauchy-Schwarz consequence |
| Trigonometry-free two-sided shell bound (L1449) | N1 | Elementary; asymptotics are classical |
| Fold identity for the rounding window (L1317) | N1 | Cubic discriminant, factored |
| Damped waves, helix separation, frame of return | N0 | Elementary |

## 5. What would falsify this

- A symmetric `M >= 0` and symmetric `H` with a complex eigenvalue pair in `M H`.
- A velocity with `F.e = 0`, `F.s = 0`, `F != 0`, `e = c s` written as `J e + M s` with both degeneracies.
- A friction-only fit to a damped oscillator with bounded momentum mobility through a turning point.
- An even `N` with `N^2 d > 8` or `(N^2+1) d < 2`.
- A nearest-neighbour rule that signals outside its cone, or a nonlocal one that never does.
- Any of the 31 tampered controls being accepted, or a kernel replay that fails.

Physical content enters only through the identifications (`J`, `M`, lapse, hop rates). An experiment can refute an identification, not the algebra.

## 6. Limits

- The rotation and volume theorems are for constant `M` and quadratic `V`. The structure theorems are pointwise: nothing is proved about smoothness of `J` and `M` between states.
- The Jacobi identity for `J` is not assumed and not shown. `J` here means skew, not Poisson.
- Volume preservation is the infinitesimal, zero-divergence form.
- The shell theorem covers even `N` on a circle, not higher spheres. Reversal covers two power laws. The merging law covers Lennard-Jones and Morse in reduced form. Yukawa potentials are not treated.
- The gravitational statements concern the radial-time block of the static exterior metric only.
- Domain-by-domain demagnetisation and loss caused by observation are not modelled.
- Exact models illustrate; finite sweeps are not proofs. Time-stepping, chain, recovered-time and implicit-heat results have no Lean counterpart.
