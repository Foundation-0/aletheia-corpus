# VERDICT: OPUS56_WAVE3_CLOCKWALL_COMPLETE

Audit of `CLOCK_WALL.md` §1–§7 (`Foundation-0/continuum#102` at `d4782cb2`), 2026-12-29. The peer scripts were read for conventions only; no code or algebra was taken from them. Not peer reviewed. "New" means not in the note; priority was not searched.

**Check IDs:** `A` = `clockwall_action.py`, `B` = `clockwall_bg_flux.py`, `S` = `clockwall_5d_spin.py`.
**Evidence:** `EXACT` = symbolic or rational identity. `NUM` = floating point, on the listed runs only. `HAND` = written argument, not machine-checked.

## 0. Did we break it?

**The theorems hold. Three of the headline readings do not.** The second-order action, the kinetic determinant with its 81 terms, both radius floors and Theorem 7 all survive an independent derivation.

**What breaks**

1. **"No singularity" is too strong.** Without radiation, light rays along z reach the end of the charged interior at finite affine length. The curvature seen along such a ray grows from cycle to cycle, up to 5e11 in our runs, while every scalar stays bounded. This answers the question the note leaves open in §4. (`B4a–4f`)
2. **"Spin does the same job as charge" fails without exact symmetry.** If the two equal axes differ, J is not conserved. In 6 of 8 deformed runs J falls by more than 99% and all three axes end below the floor of Theorem 5. Theorem 5 itself stands, because it assumes the symmetry. (`S1j, 5a–5c`)
3. **"Then fade" fails for long waves.** The published 230× wave is still at 204 when its run ends. With E_c = 10⁴ the gain is 8.3·10⁴. Over several clock cycles, light reaches a higher maximum in every cycle. (`A8b–8e`)

**What needs a qualification**

4. **Theorem 6 holds for the action, not for the wave equation.** K enters the even potential after integration by parts, and K as a function of the state is what differs from general relativity. (`A2g, 2h`)
5. **The instantaneous mode is physical here.** The zero of the lapse operator is a coordinate effect in general relativity but not with the clock wall. It is never reached at real time. (`A7a, 7b`)
6. **The extension is not unique.** The lapse has a free solution exp(−mℓ), which only the assumed symmetry along z removes. (`B2c–2e`)
7. **"Never doubled" depends on the chosen k.** Waves tuned to the frame dragging, k ≈ −2w, grow 10 to 37 times. (`S4e`)
8. **Theorem 3 needs s > 0 in its statement.** (`B3f`)

**What is confirmed**

9. §5 for every ℓ at once, with no fit in ℓ: two gravity and two light waves, no ghost, all at the speed of light. (`A1a–6b`)
10. Coupled light perturbations were included in the note, and they do not break positivity. (`A2c, 2d, 9c`)
11. Theorem 7 in the spinning interior by brute force. This is the second derivation the note says is missing. (`S4a–4c`)

**What is new**

12. **Both floors can be settled.** The charge floor is sharp. The spin floor can be raised, with 3·2^{1/3} ≈ 3.78 in place of 2, and is then sharp. (`B3b`, `S2b, 2c`)
13. **Negative flux:** a ~ (t\*−t)², r ~ 1/(t\*−t), Riem² → 84/(t\*−t)⁴. Once a stated trap is entered, no bounded E(φ) avoids the end. (`B5a–5d`)
14. **Exact axis laws** in four and five dimensions. (`B4a`, `S1i`)

## 1. Claim ledger

| # | Claim in `CLOCK_WALL.md` | Verdict | Evidence |
|---|---|---|---|
| 1.1 | Theorem 1, only one horizon | CONFIRMED_WITH_QUALIFICATIONS: identity tested on two examples; the general step rests on `ROTATION.md` Theorem 3.4 | EXACT + HAND (`B2f`) |
| 2.1 | K² = (3/2)E(1 − E/E_c), \|K\| ≤ √(3E_c/8) | CONFIRMED | EXACT (`B1c`) |
| 2.2 | E = (2/3)φ² is general relativity | CONFIRMED | EXACT (`A1d`, `B1d`) |
| 2.3 | Charged and rotating holes stay exact outside, g = 2 | CONFIRMED on slices with K = φ = 0 | EXACT + HAND (`B2a, 2b`) |
| 3.1 | Interior equations, with radiation | CONFIRMED | EXACT (`B1a, 1b`) |
| 3.2 | Start at 2r² − 3Mr + Q² = 0, three continuous derivatives | CONFIRMED | EXACT (`B1d, 1e`) |
| 3.3 | The extension is natural but not forced | CONFIRMED, and made precise | EXACT (`B2c–2e`) |
| 4.1 | Theorem 2, floor on r, bounded curvature scalars | CONFIRMED; the floor is sharp | EXACT + NUM (`B3a–3e`) |
| 4.2 | "No singularity" in the charged interior | FALSIFIED as a statement about light rays when μ = 0 | EXACT law + NUM, 4 runs (`B4a–4f`) |
| 4.3 | Theorem 3, the neutral case ends | CONFIRMED_WITH_QUALIFICATIONS: s > 0 is needed | NUM (`B3d, 3f`) |
| 4.4 | Table of six interiors | CONFIRMED within 1% | NUM (`B3d, 3x`) |
| 4.5 | Steady negative energy destroys it | CONFIRMED in 18 runs, and extended | EXACT + NUM (`B5a–5d`) |
| 5.1 | Second-order action and its symmetries | CONFIRMED for all ℓ | EXACT (`A1a–1f`) |
| 5.2 | det = 16L²(L−2)(L+κ+r²φ̇)²/D, 81 positive terms | CONFIRMED | EXACT (`A2b, 2c`) |
| 5.3 | Twist kinetic matrix | CONFIRMED | EXACT (`A2f`) |
| 5.4 | ℓ = 1 carries only light, ℓ = 0 no wave | CONFIRMED; ℓ = 0 for k ≠ 0 | EXACT (`A3a–3c`) |
| 5.5 | Instantaneous part never breaks down | CONFIRMED at real time; the mode is physical | EXACT + NUM (`A2e, 4d, 7a–7c`) |
| 5.6 | All waves at the speed of light | CONFIRMED, exact at leading order | EXACT (`A6a`) |
| 5.7 | Amplification table | CONFIRMED within 5% | NUM (`A8a`) |
| 5.8 | "Then fade as the interior expands" | FALSIFIED for the longest waves | NUM (`A8b–8e`) |
| 6.1 | 5D equations; Myers–Perry recovered | CONFIRMED | EXACT; Ricci-flat to 40 digits (`S1a–1h, 2e`) |
| 6.2 | Theorem 5 and its coefficients 16, 2, 4 | CONFIRMED; a better, sharp floor exists | EXACT (`S2a–2d`) |
| 6.3 | "Spin does the same job as charge" | FALSIFIED as a robust statement; true with exact symmetry | EXACT torque + NUM (`S1j, 5a–5c`) |
| 6.4 | Table of four spinning interiors | CONFIRMED within 0.5% | NUM (`S3a, 3b`) |
| 6.5 | 4D estimate, average 12J²/r⁶ | PARTIAL: average correct, but the local value is 18J² sin²ϑ/r⁶ | EXACT (`S6a, 6b`) |
| 7.1 | Theorem 6 | CONFIRMED_WITH_QUALIFICATIONS, item 4 above | EXACT in the 4D charged case (`A2g, 2h`); general proof HAND |
| 7.2 | Theorem 7 for any dimension | CONFIRMED | EXACT (`S4a`); NUM on 300 spinning states to 1e-8 (`S4c`) |
| 7.3 | Agrees with D of §5 at Q = 0 | CONFIRMED | EXACT (`A5a`) |
| 7.4 | 5D dip, never below −1/24 | CONFIRMED; 2 of 300 states dip, lowest −0.0329 | EXACT + NUM (`S4b, 4c`) |
| 7.5 | Charge 2 waves never doubled | CONFIRMED_WITH_QUALIFICATIONS: true at small k, not at tuned k | NUM (`S4d, 4e`) |
| N1 | Sharp floors | NEW_THEOREM | EXACT (`B3b`, `S2b, 2c`) |
| N2 | Null incompleteness for Q ≠ 0, μ = 0, once s < 0 and r > √2 \|Q\| | NEW_THEOREM; that this region is entered is NUM | §3.2 (`B4a–4d`) |
| N3 | End theorem for negative flux with any bounded wall | NEW_THEOREM, conditional on the trap | §3.3 (`B5d`) |
| N4 | Spin torque dJ/dt = −bw(r₁² − r₂²)²/(a r₁r₂) | NEW_THEOREM | EXACT (`S1j`) |

**Not tested:** the mass evolution numbers and the literature statements in §8, the ghost-field literature in §1, the jump of the slice acceleration in §3, and the six runs with P = 5/2 and 4 in §7.

## 2. The second-order action (§5)

**Method.** A spherical harmonic is replaced by an isotropic random field. Its averages are polynomials in L = ℓ(ℓ+1), so L stays symbolic and nothing is fitted. All fields are kept, so the symmetries are tested before any field is removed. A deliberately changed coefficient breaks the identities (`A1f`).

**Number of waves.** At fixed k there are five constraints on a 12-dimensional phase space, three first class and two second class. That leaves 12 − 6 − 2 = 4, two waves in the even sector (`A4a–4c`). No third scalar appears.

| Sector | Result | Check |
|---|---|---|
| Even, ℓ ≥ 2 | det = 16L²(L−2)(L+κ+r²φ̇)²/D; D has 81 terms, smallest coefficient 4 | `A2b, 2c` |
| Even, second minor | positive by the same argument, so the matrix is positive definite without using E ≥ 0 | `A2d` |
| Twist, ℓ ≥ 2 | diag(L(L−2)/(L−2+κ), 4L) | `A2f` |
| ℓ = 1 | the gravity field drops out of kinetic, mixing and potential terms; light has positive kinetic term | `A3a, 3b` |
| ℓ = 0, k ≠ 0 | no velocity left, determinant −(16/3)(κ + r²φ̇)² | `A3c` |

**Zeros and strong coupling.** L + κ + r²φ̇ cannot vanish, because r²φ̇ = 1 + 3r²s² + r²E ≥ 1. This holds at the bounce, at E′ = 0, and at E = 0 or E_c (HAND, from `B1a`). Over 400,000 sampled states the smallest kinetic eigenvalue relative to the empty state is 0.845 (`A9a`). This is a sample, not a bound.

**Speeds and stiffness.** At leading order the stiffness is (κ + L) times the kinetic matrix, so c_r² = c_Ω² = 1 in both parities (`A6a`). The first correction is gravity–light mixing, ω = |k| ± (Q/r²) sin θ, as in general relativity (`A6b`). Among 168,757 short waves none has stiffness of the wrong sign. Among all sampled states 24% (even) and 31% (twist) do, which means slow growth on the scale of the background (`A9b`).

**Instantaneous mode.** The second-class bracket is a constant times L + κ + r²φ̇, the lapse operator (`A4d`). Carrying a solution once around its zero in complex time gives the identity in general relativity. With the clock wall it gives a non-trivial matrix with both eigenvalues 1, that is, a logarithm (`A7a, 7b`). So the mode is elliptic and real. It adds no wave and causes no divergence at real time.

**Light.** δA was not frozen in the note. The mixing entry A₁₂ is not zero, and gravity stays positive whether light is frozen or eliminated (`A9c`).

**Amplification**

| Wave | Q | E_c | ℓ | k | Clock cycles | Largest gravity | At the end | Largest light |
|---|---|---|---|---|---|---|---|---|
| twist | 0.2 | 300 | 3 | 0.0001 | 2.0 | 230 | 204 | 3.9 |
| twist | 0.2 | 1000 | 3 | 0 | 2.0 | 5.0·10³ | 5.0·10³ | 28 |
| twist | 0.2 | 10⁴ | 3 | 0 | 2.0 | 8.3·10⁴ | 8.3·10⁴ | 94 |
| twist | 0.2 | 300 | 2 | 0 | 2.9 | 2.1·10³ | 13 | 33 |
| even | 0.2 | 300 | 3 | 10⁻⁵ | 2.9 | 13.9 | 13.9 | 44 |

A linear treatment therefore needs initial disturbances well below 10⁻⁵ at large E_c. Nonlinear backreaction was not computed.

## 3. Background, gluing and negative flux

### 3.1 What selects the interior

- The outside slices with K = 0 pile up at 2r² − 3Mr + Q² = 0. This is a spacelike surface between the horizons, not a null one (`B2c`).
- Their lapse dies as exp(−mℓ), with m² = 1/r² + 3s². That function solves the lapse equation without a source (`B2d`).
- Inside, N = 1 + c·exp(−mℓ) solves the lapse equation for every c (`B2e`).

So the failure of uniqueness lies in the elliptic lapse equation. The missing input is a boundary condition along z. Symmetry along z sets c = 0, but the theory does not. We found no principle that does.

### 3.2 Light rays

For all Q, μ and any wall:

    (a r² s)˙ = a(1 − 2Q²/r²)/3 + μ/(3a).

*Null incompleteness (HAND from `B4a, 4b`).* Let μ = 0, r > √2|Q| and s < 0. Then s² − K²/9 = E²/(6E_c) + (1 − Q²/r²)/(3r²) > 0, so ṙ > 0 and s stays negative. The left side rises but stays below zero, so ∫a dt ≤ 3|a r² s|/(1 − 2Q²/r²). Affine length along z is ∫a dt. ∎

| Q | E_c | Affine length after entry | Proved bound |
|---|---|---|---|
| 0.9 | 30 | 0.411 | 0.856 |
| 0.2 | 300 | 2.054 | 4.574 |
| 0.5 | 3 | 1.552 | 2.795 |
| 0.1 | 1000 | 2.433 | 5.180 |

Ric(k,k) along such a ray grows by orders of magnitude over the followed cycles, for example 40, 1.5·10³, 4.8·10¹¹ at Q = 0.2 (`B4f`). Unlimited growth is an extrapolation from these runs. Steady positive radiation changes this: the length keeps growing up to t = 3000 (`B4g`).

### 3.3 Steady negative flux

| | Wave 2: logarithmic curvature wall | Clock wall |
|---|---|---|
| Trigger | C < 0 at an inner horizon | μ < 0 in the interior |
| Mechanism | the wall variable reaches the open side of the logarithm | the stream adds 2\|μ\|/(a r)² to the shear energy, and a r → 0 |
| End | W → ∞ at finite radius, v\* = κ⁻¹ ln(1/\|c\|) in the thin-layer variable | a → 0 and r → ∞, Riem² → 84/(t\*−t)⁴, K bounded |
| Two-sided bound | cures it | does not |
| Limiting quantity | the wall function | the shear, which the wall does not bound |

*End theorem (HAND from `B5d`).* Let 0 ≤ E, |K| ≤ k_m, s < 0, r > |Q|, x = a r and c = √(|μ|/3). The constraint gives s ≤ −c/x, so ẋ ≤ (2/3)k_m x − c. If x < 3c/(2k_m), x reaches zero within (3/(2k_m)) ln[1/(1 − 2k_m x/(3c))]. ∎

All 18 runs entered this region, with μ from −0.1 to −10⁻¹⁰ and three wall shapes (`B5a`). We did not prove that every solution enters it.

**Quantum flux.** The two-dimensional estimate gives −Nκ²/48π at a true inner horizon (`B6a`). Inside the clock wall the same estimate changes sign and is below 3·10⁻²¹ after t = 10⁴ (`B6b`). So steady μ < 0 may be the wrong model there. This is a test-field estimate for one interior, not a solution with backreaction.

## 4. Five dimensions and spin waves

### 4.1 Background

The squashed sphere has curvature 8/r² − 2b²/r⁴, independent of w. The constraint, all field equations and φ̇ follow from the reduced action. Myers–Perry solves the case E = (3/4)φ² with J = 4MA (`S1a–1h`).

**Floor.** The published bound is correct (`S2a`). It bounds two terms separately. Bounding their sum gives

    E_c r⁴ + 8r² ≥ 3·2^{1/3} |J|^{2/3},     r² ≥ (√(16 + 3·2^{1/3} E_c |J|^{2/3}) − 4)/E_c,

and a time-symmetric bounce attains it (`S2b, 2c`).

| J | E_c | Smallest r | Floor in the note | Sharp floor |
|---|---|---|---|---|
| 2 | 30 | 0.6638 | 0.4672 | 0.5774 |
| 0.4 | 1000 | 0.2335 | 0.1709 | 0.2037 |
| 0.04 | 1000 | 0.1960 | 0.1087 | 0.1319 |

**Light rays in 5D: OPEN.** The matching axis law is exact (`S1i`), but its right side turns negative after entry in all three runs, so the proof of §3.2 does not carry over (`S3c`).

### 4.2 Without the exact symmetry

The first slice was deformed to sphere axes r e^β, r e^−β, b, and the full nonlinear homogeneous equations were solved. Constraints hold to 2·10⁻⁹ and the exact action is stationary to 2·10⁻⁴ (`S5a`).

| J | E_c | β | End t | J at the end | Largest axis at the end | Floor (note) | Outcome |
|---|---|---|---|---|---|---|---|
| 2 | 30 | 0.10 | 20.0 | 8.5e-3 | 0.276 | 0.467 | below the floor |
| 2 | 30 | 0.15 | 7.8 | 2.6e-3 | 0.136 | 0.467 | below the floor |
| 2 | 30 | 0.20 | 7.1 | 1.2e-3 | 0.122 | 0.467 | below the floor |
| 2 | 30 | 0.30 | 6.0 | 8.4e-4 | 0.105 | 0.467 | below the floor |
| 0.4 | 1000 | 0.05 | 5.9 | 9.0e-6 | 0.020 | 0.171 | below the floor |
| 0.4 | 1000 | 0.10 | 4.0 | 7.9e-2 | 0.936 | 0.171 | open when stopped |
| 0.4 | 1000 | 0.20 | 4.0 | 8.5e-2 | 1.425 | 0.171 | open when stopped |
| 0.4 | 1000 | 0.30 | 2.8 | 9.3e-6 | 0.020 | 0.171 | below the floor |

- **Why.** Unequal axes let the frame dragging exert a torque, and J leaks away. Charge is protected by Gauss's law; this spin is protected only by the symmetry.
- **Small deformations delay the loss.** At β = 0.05 and 0.1 the interior first re-expands for several cycles.
- **Limits.** The runs stop at a set size or cycle count. That a singularity follows was not proved. We do not know whether every non-zero β ends this way.

### 4.3 Waves

- **Kinetic matrix.** On 300 random spinning states, exactly one eigenvalue per scalar harmonic is non-trivial, and it matches Theorem 7 to 1e-8 (`S4c`). It can be negative only for 1/2 < Σ²/Λ < 3/4 (`S4b`). The formula does not contain E, so the dip is not specific to the clock wall (HAND).
- **Gradient.** All ten j = 0 waves were followed. The linear momentum constraints hold to 1e-5, and charge 2 agrees with its decoupled equation to 1e-4 (`S4f`). A separate high-frequency expansion was not made in 5D.
- **Tuned waves.** For k ≈ −2w the term (k + 2w)²/a² nearly cancels late in the cycle, and ω² becomes negative on the way.

| J | E_c | k | Cycles | Largest | At the end |
|---|---|---|---|---|---|
| 2 | 30 | −4.67 | 0.95 | 10.5 | 9.0 |
| 0.4 | 1000 | −39.2 | 0.95 | 29.1 | 29.1 |
| 0.4 | 10⁴ | −41.6 | 0.95 | 37.4 | 37.4 |
| 0.04 | 1000 | −408 | 0.95 | 31.7 | 31.7 |
| 2 | 30 | −4.96 | 1.90 | 21.8 | 21.2 |
| 0.4 | 1000 | −42.6 | 1.90 | 29.2 | 2.7 |

- **Charge 1** reaches 9.1 at J = 2, k = 2.46 and is still at its maximum when the run stops. Charges 0 and 1 stay below 10 in the six runs (`S4g`).
- **Not covered:** j > 0 for charges 0 and 1, inhomogeneous nonlinear evolution, and superradiance from outside.

### 4.4 Kerr

- The average shear energy 12J²/r⁶ is right. Locally it is 18J² sin²ϑ/r⁶ and vanishes on the axis (`S6a, 6b`).
- The floor argument is pointwise, so at the poles it gives nothing.
- Two equal spins turn the 3-sphere without a fixed point. Kerr leaves an axis fixed (`S6c`).
- The 5D result also depends on a symmetry that Kerr does not have, and §4.2 shows that breaking it matters.

So the 5D case is weak evidence for Kerr, and the 4D question stays open.

## 5. SOP-27 bedrock

**Why there is no ghost.** The wall acts on K, which contains only first time derivatives of the metric. The momentum of K is φ, which is uniform. This gives one second-class pair that removes the would-be scalar and leaves second-order equations. A wall on curvature acts on second derivatives and has to pay with an extra field or a changed kinetic term.

| Tier | Question | Finding | Control that breaks it |
|---|---|---|---|
| T1 Implementation or capacity? | Is sin² essential? | No. The kinetic matrix contains neither E nor K (`A2g`). A bounded E with bounded K is enough for the floor | Unbounded E = (2/3)φ² brings back the inner horizon (`B1d`) |
| T2 Change the representation | Is it a choice of coordinates? | No. Changes of time are not a symmetry (`A1e`), and the instantaneous mode cannot be removed (`A7b`) | Making the clock local with E = (2/3)φ² restores the symmetry (`A1d`) |
| T3 Invert the question | What does the wall not bound? | The shear. Its sources decide everything: charge stops the collapse, negative flux drives it, and spin works only while conserved (`B3a, 5d`, `S1j`) | μ < 0; β ≠ 0; Q = J = 0 |
| T4 Stop | What is left? | A Hamiltonian constraint with one capped term, plus an elliptic lapse equation. Peeling further only changes words | – |

**The price**

| Price | Where it shows |
|---|---|
| Preferred time, lost time symmetry | `A1e` |
| Elliptic, instantaneous lapse mode | `A4d, 7b` |
| Interior not fixed by the outside | `B2e` |
| Light rays end at finite affine length (μ = 0) | `B4d` |
| Large gain for long waves | `A8c, 8d` |
| No protection from negative flux | `B5d` |

Strong coupling is not part of the price in the states sampled (`A9a`).

`BEDROCK_MARKER: YES` · `SECOND_ORDER_EMERGENCE: NONE`

## 6. Receipts and replies

### 6.1 R4

Modes: `-I -B`, `-I -O -B`, `-I -B -W error`. CPU only.

| Script | Modes | Checks | Script sha256 | Output sha256 |
|---|---|---|---|---|
| `clockwall_action.py` | 3/3 | 35/35 | `ecf898b0eb8f9555` | `be5d529d1518a282` |
| `clockwall_bg_flux.py` | 3/3 | 31/31 | `b5e3e9a62ff6a501` | `0093c26903a0d50f` |
| `clockwall_5d_spin.py` | 3/3 | 31/31 | `9ac8e91f9c2ae01b` | `b39723a78a15421f` |

All runs exit 0 with empty stderr and byte-identical output. There are no `assert` statements (AST check), no host paths, and no bytecode was written.

**Changes made in the final session,** all in `clockwall_5d_spin.py`:

- **Stalled runs.** Two wave runs stalled because the absolute tolerance 1e-10 lay below rounding noise. It is now 1e-8. The acceptance limits were not changed, and the independent tests pass with room to spare.
- **Check 5c reversed.** An earlier version said small deformations stay regular. Longer runs showed the opposite.
- **Check 3c withdrawn.** An earlier version claimed null incompleteness in 5D. It failed, so the check now records that the proof does not carry over.
- **Check 5b tightened.** Its test was half as strict as its text.

### 6.2 Draft reply for `#102`

> Independent check of `CLOCK_WALL.md` at `d4782cb`, no shared code, 97 checks.
>
> **Holds:** the second-order action for all ℓ at once, det = 16L²(L−2)(L+κ+r²φ̇)²/D with 81 positive terms, unit speeds, ℓ = 0 and 1, both floors, and Theorem 7. For the spinning 5D interior I tested Theorem 7 by brute force on 300 states, and it agrees to 1e-8.
>
> **Please change:**
> 1. "No singularity": for μ = 0, (a r² s)˙ = a(1 − 2Q²/r²)/3. Once s < 0 and r > √2|Q|, light rays along z have finite affine length, and Ric(k,k) grows from cycle to cycle.
> 2. "Spin does the same job as charge": with unequal axes, dJ/dt = −bw(r₁² − r₂²)²/(a r₁r₂). In 6 of 8 deformed runs over 99% of J is lost and all axes fall below your floor. Theorem 5 is fine, but it needs the exact symmetry.
> 3. "Then fade": the 230× wave is still at 204 at the end, and with E_c = 10⁴ the gain is 8·10⁴.
> 4. "Never doubled" is for small k. At k ≈ −2w the growth is 10 to 37 times.
> 5. Theorem 3 needs s > 0 in its statement.
>
> **You can strengthen:** the charge floor is sharp. In the spin floor, 2 can be replaced by 3·2^{1/3}, and then it is sharp too.
>
> **Your question on the extension:** inside, N = 1 + c·exp(−mℓ) solves the lapse equation for every c. Only symmetry along z sets c = 0.
>
> **Negative flux:** a ~ (t\*−t)², r ~ 1/(t\*−t). Once a r is small enough with s < 0, no bounded E(φ) helps. The two-dimensional estimate inside your wall changes sign and dies out, though, so a steady flux may be the wrong model.

### 6.3 Draft reply for `#104`

> On C < 0: a wall bounded on both sides avoids the blow-up for the curvature wall, but not for the clock wall of `#102`. There the shear diverges, and the wall does not bound it. The two cases should not share one conclusion.

### 6.4 Limits

- Theorems marked HAND are short written arguments. The scripts check their identities, not the logic.
- "Largest" values are taken at the integrator's own steps, so they can be slightly low.
- Nothing here treats inhomogeneous nonlinear evolution or quantum backreaction.
- The `.log` files in this directory are session logs. They are not in `SHA256SUMS` and should not be shipped.
