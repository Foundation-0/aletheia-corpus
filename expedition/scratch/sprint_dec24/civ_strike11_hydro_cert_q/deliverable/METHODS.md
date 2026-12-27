# HydroCert-Q methods

HydroCert-Q verifies pressure limits and valve schedules on a discrete one-dimensional pipe grid. A generator encloses each state between rational bounds. A separate checker derives the required bounds from the problem data and the preceding state.

## Pipe and grid

H denotes piezometric head, z elevation and H − z gauge pressure head, all in metres. The atmospheric outlet sits at zero elevation and zero gauge head. The vapour threshold is −10 m of pressure head. Let Q be discharge, A constant pipe area, V = Q/A mean velocity, D diameter, f the Darcy friction factor, a wave speed and g = 981/100 m/s².

The model drops convective terms and uses quasi-steady friction. The [review by Bergant, Simpson and Tijsseling](https://atijssel.win.tue.nl/pdf_files/Bergant-Simpson-Tijsseling_2006.pdf) describes the characteristic equations and discrete cavity models. The specific update checked here starts from

    H_t + (a²/g) V_x = 0
    V_t + g H_x + f V |V| / (2D) = 0.

Divide length L into N reaches. For each fixed parameter triple use dx = L/N, dt = dx/a and t_n = n dt. With reservoir head Hr, set h = H − Hr, b = a/g, B = b/A and R = f dx/(2g D A²). Then bV = BQ. The two characteristics travel one reach per step.

    F = h + bV                 G = h − bV
    C+ at i+1 = F_i − R Q_i |Q_i|
    C− at i−1 = G_i + R Q_i |Q_i|

For a given reach each source uses the velocity on the side facing that reach. Written in terms of velocity, the signed head loss is k d |d| with d = F − G = 2bV and k = f dx g/(8D a²). This removes A and any need to approximate π. On reverse flow the loss changes sign.

At a liquid interior node the arrivals p = C+ and m = C− give h = (p + m)/2 and bV = (p − m)/2. A reservoir reflects the incoming wave with opposite sign. The pump prescribes Vp = V0 max(1 − t/0.2, 0) and sends F = m + 2bVp while liquid.

## Initial state and outlet

At the valve, Qv = Cd τ sqrt(max(H − Hatm, 0)), with Hatm = 0 and K = Cd/A. Hardware fixes K². The steady solution with the valve open uses s = f L/(2gD).

    V0² = K² Hr / (1 + K² s)
    loss = s V0²
    h_i = −(i/N) loss

V0² increases with Hr and decreases with f. The loss increases with both. Bound these quantities separately before enclosing h ± bV0. For the pump with the reservoir downstream, V0 is prescribed and h_i = (1 − i/N) s V0². The pump model requires point parameters.

For an incoming F put P = F + Hr and θ = K² (b τ)². At positive opening the checker requires P > 0. Solving H + b K τ sqrt(H) = P for the nonnegative root gives

    G = F + θ − sqrt(x)
    x = θ² + 4 θ P.

A shut valve gives G = F. For θ > 0 the outgoing wave decreases with Hr and θ at fixed F. In particular θ + 2P exceeds sqrt(x) since (θ + 2P)² − x = 4P². As a function of F, G has derivative 1 − 2θ/sqrt(x) and is convex. Its maximum is at an endpoint. Its minimum also needs the interior candidate P = 3θ/4, where G = −Hr − θ/4.

The generator uses integer square root and verifies 0 ≤ Lr ≤ Ur and Lr² ≤ x ≤ Ur². The checker uses signed comparisons only. For a proposed G bound y, put w = F + θ − y. An upper bound requires w ≤ 0 or w² ≤ x. A lower bound requires w ≥ 0 and w² ≥ x. The checker also tests the next grid point inward and checks the initial square roots by squaring.

## Interval proof for the gravity main

The 8 km main has D = 0.8 m, K² = 4/3 and elevation 30(1 − i/N) m. The linear schedule goes from 1 to 0 in 96 s. The staged schedule joins (0 s, 1), (16 s, 11/50) and (96 s, 0) by straight segments. Both then stay closed. Certificate 3 uses N = 8 and the Cartesian product of these closed intervals.

| Parameter | Nominal | Range | Equal subdivisions |
|---|---|---|---|
| a in m/s | 1000 | [950, 1050] | 8 |
| f | 0.018 | [0.0153, 0.0207] | 6 |
| Hr in m | 62 | [60.14, 63.86] | 2 |

The checker reconstructs all 96 closed cells and checks each exactly once. A real triple stays fixed during its run. At a common index n, times differ across speeds. For a cell [a₋, a₊] the step ranges from dx/a₊ to dx/a₋. Each trajectory satisfies dx = a dt. The certificate covers the grid of each trajectory and makes no interpolation claim at common physical times.

Both a and τ(n dx/a) are nonnegative and nondecreasing with a, including at the knee and final closure. Thus θ takes its extremes at the speed endpoints. The impedance b increases with a, while k ranges from f₋ dx g/(8D a₊²) to f₊ dx g/(8D a₋²). R itself is independent of speed for fixed dx and f.

Each step encloses these factors and the incoming waves in a product of intervals. This can widen a tube because the product admits incompatible combinations. It still contains the values for each fixed triple. The proof requires no monotonicity of peak head in any parameter.

For each fixed k the two partial derivatives of either reach update are 1 − 2k|d| and 2k|d| in the appropriate order. The checker requires 4 k_max |d| ≤ 1 over the whole source interval. Hence the two lower endpoints give the minimum and the two upper endpoints the maximum for fixed k. Choose k at the adverse endpoint according to the sign of d and the characteristic.

At a clamped source the companion wave equals twice the relative vapour head minus the outgoing wave. The resulting derivative is 1 − 4k|d|. The same test therefore covers this paired update. The initial bounds, reach updates and boundary bounds prove enclosure by induction. Each new lower endpoint rounds down and each upper endpoint rounds up.

## Cavity volume and collapse

For certificate 2 the 1.2 km main has D = 0.6 m, a = 1100 m/s, f = 0.016, Hr = 80 m and V0 = 1 m/s. Elevation is −80(i/N)(1 − i/N) m. Use relative vapour head v = z − 10 − Hr and X = b Vcav/(A dt). With the arrivals held fixed for the step, the trial increment J is b(Vout − Vin).

    b Vout = v − m
    b Vin  = p − v  (interior)  or  b Vp  (pump)
    J = 2v − p − m  (interior)  or  v − m − b Vp  (pump)
    trial = X + J

If trial is positive the new X equals trial and H = z − 10. The outgoing waves are F = 2v − m downstream and G = 2v − p upstream. At the pump the stored G is the incoming m. For nonpositive trial the liquid update applies and the final volume is zero. Any interval straddling the two decisions fails.

When X > 0 and trial ≤ 0, the cavity drains for fraction λ = X/(−J) of the step. For drain bounds [d₋, d₊] the checker requires 0 < X₊ ≤ d₋ and verifies [X₋/d₊, X₊/d₋] for λ. Thus X + λJ = 0 for the actual state. The remaining liquid fraction has equal inflow and outflow. With X = 0 and trial ≤ 0 the whole step is liquid.

This gives ΔVcav = (Qout − Qin) dt using step-average flows. It avoids counting a negative trial volume as discharge after collapse. The model uses the liquid end state for the next reach step. It does not resolve wave travel within a step. The two wet tubes record nine completed collapses. Cavities still open at the horizon have no claimed collapse time.

## Horizons and peak comparisons

The penstock in certificate 1 has L = 12 km, D = 1.5 m, a = 1200 m/s, f = 0.016 and Hr = 450 m. Elevation falls linearly from 400 m to zero. The valve closes linearly. The Joukowsky rise a V0/g is added separately to the initial valve head and to Hr. In certificates 1 and 2 every earlier step at the reported breach node must have an upper head bound at or below the limit.

For a closed end and a liquid model let M be the largest absolute final wave bound. If 8 k_max M ≤ 1, the friction map is monotone on [−M, M]² and fixes both constant corners. Both boundaries preserve this range. Induction gives |H − Hr| ≤ M at every later step. For staged closure, Hr_min − M − max(z) also certifies the pressure floor and keeps the liquid model valid.

| Certificate | Grid and horizon | Checked comparison |
|---|---|---|
| 1 | N = 20, 40 through 24 s | Valve breach and unique peak after an 8 s closure. The initial 3 m/s flow loses f L V0²/(2gD) before the valve. |
| 2 | N = 16, 32 through 6L/a | First pump breach after collapse and unique pump peak. The tail bound applies only to the comparator with cavitation disabled. |
| 3 | N = 8, n_close = ceil(96 a₊/dx) | Linear through n_close + 1. Staged through n_close + 24 plus the tail bound. |
| 3, nominal only | N = 16, 32 through 108 s | Both schedules checked on finite windows at the central triple. |
| 4 | N = 16 through 160 s | Two pairs of adjacent knee times, each with two extra points one second outside the pair. |

For each cell let L1 bound the linear peak valve rise above Hr from below in its window. Let U2 bound the staged rise over every node and all steps from above. The checker requires L1 > U2 ≥ 0. A later linear peak could only increase the denominator. The linear window stays above vapour. Its peak time and later liquid behaviour are outside the claim.

For initial friction loss in [h₋, h₊], the adverse shared loss is h₊ because (U2 + h)/(L1 + h) increases with h. Each reduction below must reach 2/5. The staged pressure head must also exceed the vapour threshold by more than 5 m.

    Static, across cells   1 − max(U2) / min(L1)
    Steady, within cells   min(1 − (U2 + h₊)/(L1 + h₊))
    Steady, across cells   1 − max(U2 + h₊) / min(L1 + h₋)

Certificate 4 uses the nominal gravity main and an opening of 11/50 at the knee. It compares maximum H to the stated head limit and minimum H − z to −10 m. Crossing the vapour threshold in a liquid calculation indicates onset only. This case does not simulate the subsequent cavity.

## Verification and scope

The checker imports only the Python standard library. It fixes the physical data, schedules, horizons, precision, thresholds and cell order. It reconstructs the arrival intervals, checks every bound, rejects slack of one grid unit or more in rounded images and recomputes every claim. The checks rely on exact integer and Fraction arithmetic and the analytic arguments above.

Each tube row stores the lower and upper F bounds followed by the lower and upper G bounds in units of 2^−bits m. Certificates 1, 2 and 4 use 40 bits. Certificate 3 uses 12 bits for the box and 24 for the nominal refinements. Cavity rows store step, node and the two scaled X bounds. Collapse rows store step, node and two rational fractions of the step ending there.

Format `hydrocert-q/2` requires sorted compact ASCII JSON with one final newline. Rationals use reduced numerator/denominator strings. Duplicate keys, decimal tokens, noncanonical encodings and booleans in integer fields fail. The `--unpinned` option skips only the SHA-256 comparison. The digest covers the certificate hashes, checked claims and counts of node samples including step zero.

The mutation suite checks 16 byte edits, 13 text edits, 110 targeted changes, 100 seeded changes and 22 certificates from modified generators. Examples include a signed zero index, a changed reservoir with a recalculated valve, omitted steps and a fixed time step across a speed interval. Positive controls include exact point runs inside the box. These spot checks supplement the interval proof.

Run the commands in [Findings](FINDINGS.md) from the deliverable directory. The audit scans every Python source and instruments division during generation and checking. It rebuilds in temporary directories, compares bytes and runs both verification modes and the mutation suite under `-I -B`, `-I -O -B` and `-I -B -W error`. Only an explicit checker rejection counts as a kill.

The proofs cover discrete 1D updates. They give no convergence estimate for the continuous partial differential equations (PDEs). They exclude 3D fluid-structure interaction, unsteady friction, dissolved gas and valve mechanics. The results cannot establish the safety of an installation.
