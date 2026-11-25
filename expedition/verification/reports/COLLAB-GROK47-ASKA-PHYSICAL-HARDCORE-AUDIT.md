I'll audit the public aska-physical repos read-only, starting from the tree and the physics, materials, and manufacturing models so the defects are tied to actual equations and line citations.

Sibling repos are only metadata plus vendored certificates here; optifab is a full clone. I’ll read its physics first, then pull public sibling source read-only for line-cited defects.

Public sibling repos are on GitHub and only metadata is local. I’ll pull their verifiers at the pinned commits and read the governing equations directly.

The sibling physics lives on public `main` (the workspace has a full `optifab` clone at `401e081` and only metadata plus three certificates for the others). Line numbers below are those trees. `graph-fab` is a one-line README with no constitutive model. `dock` is a static mirror, not a solver.

## Top 8 defects

**1. Roof crown deflection omits tie elongation and is scaled by an unexplained 0.18.**
`funi-frame/verify.py:114-116` sets
`δ = 0.18 · 5 w L⁴ / (384 EI)` with `w = (q_plant + q_hung) w_bay` only. That prints 11.74 mm (`L/2044`). The same file’s thrust is the funicular `H = w L² / (8 f)` (`:103`). For a flat parabola the arc-length constraint is `S/L ≈ 1 + (8/3)(f/L)²`. With the rib treated as inextensible, tie stretch `Δ = H L / (EA)_tie` drops the rise by about **109 mm** (`L/220`). `L/360` is 66.7 mm. Their own rib-shortening factor on the thrust is `χ ≈ 0.011` (`:102-104`), so `χ/(1+χ)` is not 0.18, and self-weight (`q_dead ≈ 2.15 kPa`) is absent from `w`. Even the bare beam they start from is 65 mm without dead load and 77 mm with it.
Fix: replace the 0.18 factor with virtual work `δ = ∫ N n ds/EA + ∫ M m ds/EI` using the compatible `H` already solved at `:104`, including `q_dead`.

**2. The binding floor check is concentric flat-slab punching of a vault, under full-span load only.**
`funi-floors/verify.py:223-225` uses `V_u = w_u [L² − (c+d)²]` and `:232-233` builds `v_c` with no moment term. ACI 318-19 §22.6.4 is
`v_u = V_u/(b₀ d) + γ_v M_u c / J_c`, `γ_v = 1 − 1/(1 + (2/3)√(b₁/b₂))`.
The crown solver (`:108-141`) applies one uniform `q_live` and the funicular identity `M = w L²/8 − H f`, so a half-bay rack pattern never appears. That pattern’s quarter-span moment is `M(L/4) = w_asym L²/64`. Punching is the plant’s tightest certified margin (2208 kN / 2756 kN = 0.801 in `optifab` `verify.py:352`). The 335 mm `d` (`:203`) is a flush capital, not the 55 mm shell.
Fix: drive `V_u` and `M_u` from the patterned rack map, evaluate `v_u` on the real `d(x)`, and reject the section unless `|M/H| ≤ h/6` on the shell that actually exists at the column.

**3. CFRP shear capacity is dimensionally wrong, and the 45° dowel’s interlaminar shear is hardcoded to zero.**
`funi-floors/verify.py:146`:
`V_f = 0.75 n √2 · 65.0 · (E_f · 0.0065) · 10⁻³` kN.
The same `65.0` is a rib **width in mm** in `I = 65 h³/12` at `:115`. Force is `σ A`, so this product is N/mm, not N. The strain 0.0065 also sits above the ACI 440.2R shear cap `ε_fe ≤ 0.004`. Governing truss projection, which the file itself proves at `:52-55`, is `V_f = φ n √2 A_d (E_f ε_fe)` with `ε_fe = min(0.004, κ_v ε_fu)`.
`cfrp-truss/verify.py:674-680` sets `V_guil = 0` whenever `θ < 89°`, and `:689-690` then checks `V_guil ≤ n · 0.65 A_d · 75 MPa`. The built 45° dowel never sees that gate. A crack cuts the bar: resolve `F` into bar axes and check `τ_ILSS`, not only axial `σ = T/A_d` against 4018 MPa.
Fix: pass `A_d` into the floor shear line at `ε_fe ≤ 0.004`, and set `V_bar = F_crack · sin(ψ)` before the 75 MPa check at every `θ`.

**4. PCM ride-through is an energy bucket. The wall cannot take the leak the bucket assumes, and the skid has no phase-change effectiveness.**
`funi-frame/verify.py:142-152`: `t = (E_air + E_pcm) / (750 kW)` with `E_pcm = m (0.92·11 + 0.28·195)` kJ. The liner area used there is 5215 m², so 750 kW is **144 W/m²**. Film convection is `q = h (T_aisle − T_pc)`. At `h ≈ 8 W/m²K` and a 28°C salt-hydrate melt, that flux needs `ΔT ≈ 18 K`, which pushes the aisle through the 35°C ASHRAE A2 cap before the latent inventory is used. The skid (`:202-205`) stores `2500/30 m³` and optifab spends it as `outageDen = 6·10¹⁰ · pcm_kWh` (`formal/PlantGate.lean:176`) with effectiveness 1. Incongruent salt hydrates stratify: the useful fraction is an NTU or Stefan number, `ε = 1 − exp(−UA/ṁ c_p)`, not the full `ρ φ L`.
Fix: integrate `q = hA (T − T_pc)` until `T = 35°C`, and set usable skid energy to `ε(So) ρ V L` with a 1D thermocline. Put that energy in `outageDen`.

**5. Sorption COP is a constant pasted into the proved plant. Recooling temperature is outside the state.**
`funi-frame/verify.py:198-205` fixes `COP = 0.62`, `T_rec = 30°C`, and `Q_drv = Q_air / COP`. The reversible bound the same file writes at `:71-73` is
`COP ≤ (T_c/(T_a − T_c)) · ((T_h − T_a)/T_h)`.
At 58°C / 18°C that limit is 2.05 at 30°C (`η_II ≈ 0.30`) and **0.72 at 40°C**. Holding the same second-law fraction drops the machine to about **0.22**. Self-cooling needs `α ≥ 1/(1+COP)` (`:68-69`); at 0.22 that threshold is 0.82 against a design `α = 0.85`, and optifab’s own A-4 table already shows the load floor exploding well below the 41.5°C absolute cap. `PlantGate.driveDen` (`formal/PlantGate.lean:159-160`) multiplies by a fixed `cop` ppm. `T_a` is not a field of `Plant`.
Fix: set `COP = η_II(T_a, part load) · COP_rev(T_h, T_a, T_c)` inside `driveDen` and `coolGain`, with `η_II` anchored at 0.30 only at the 30°C design point.

**6. The venturi amplitude law adds a naked 6 to a velocity squared. That is the airflow that sets the sensor margin.**
`venturi-collars/verify.py:154-155`:
`vel_factor = √( (U_t² − U_crit²) / (U_crit² + 6) )`, then `tip = min(0.004, 0.0026 · vel_factor)`.
`U_crit ≈ 2.23 m/s` so `U_crit² ≈ 5.0 m²/s²`. The `6` is the same unit. At the 1.8 m/s turndown (`:199`, throat `1.8/0.64 = 2.81 m/s`) the tip falls from 1.99 mm to 1.34 mm. Piezo and coil power both scale as amplitude squared (`:163-171`), so harvested power moves by **(1.34/1.99)² ≈ 0.45**. Optifab’s second-tightest margin is this harvest (`optifab/verify.py:357`). The loss model (`:117-120`) is incompressible `K · ½ρ U²` with one coefficient for every half-angle `≤ 8°` and no Mach cutoff `U_t < a √(γ terms)` and no cavitation number if the collar is ever put on liquid. Design throat Mach at 6 m/s is only ~0.03, so choke is not active at the published sweep; the model also cannot see it if `β` is reduced.
Fix: delete the `+ 6` or replace it with a named saturation speed squared. Add diffuser stall (`2θ`, area ratio) to `K`, and reject states with throat Mach above ~0.3 under the incompressible `K`.

**7. “Tube buckling gain” and the mast’s local Euler load use a compressive stress no CFRP can carry.**
`fibral-rigidity/verify.py:827` sets `gain = (1+η²)/(1−η²)` (= 4.556 at `η = 0.8`) and `:865` divides the Euler–tensile density by that gain. Equal-mass radius of gyration does give `P_Euler,tube / P_Euler,solid = (1+η²)/(1−η²)`, but only while
`σ = π² E / (KL/r)²` stays below `min(σ_kink, σ_shell)`.
`:836` and `:841` set the cap to the **tensile** rule-of-mixtures stress and use `r/L = (2/π)√(σ/E)`, which is the cantilever `K = 2`. Kink-band compression is `σ_kink ≈ τ_y / (γ₀ + γ)` (or `G_m` limited), typically a fraction of tensile strength for high-modulus fiber.
`cfrp-masts/verify.py:147-148` then publishes `P_cr = π² (562.4 GPa) I / L²`. On that strut (`A ≈ 122 mm²`, `t/R = 0.22`) this is **σ = 22.8 GPa**. The certified safety factor at `:179` is that load over `3 T_pre`. Classical shell stress `E (t/R) / √(3(1−ν²))` is the same order before the NASA SP-8007 knockdown.
Fix: `P_allow = min(π² EI/(KL)², σ_kink A, γ σ_shell A)` with `K = 1` for a truss pin and `γ` from SP-8007. Do not divide density by the tube gain past that minimum.

**8. The impedance certificate’s identifiability checks do not touch the Cole Jacobian, and stray C is not a parameter.**
`impedence-analyzers/verify.py:396` “rejects” two-wire contact error by `|(620+300)−620|/620 > 0.40`. No spectrum is built and `fit_cole_with_artifact_gate` is not called. `:397` “rejects” single-frequency identification because `rank(ones(2,4)) < 4`, a constant matrix. The real map at one `ω` has rank at most 2 because `(Re Z, Im Z)` is two numbers and `θ = (R_∞, R_0, f_c, α)` is four: `rank ∂(Re Z, Im Z)/∂θ ≤ 2`.
`:253-257` fits with `C_stray` fixed at 0. A 45 pF shunt is only caught if it aliases into `T_d > 10 ns` (`:364-368`). Delamination and a contact CPE move the same Cole arc. The cell constant (`:329-335`) is the half-space kernel `V = I/(2π σ r)` and has **no thickness**. For a laminate with `t ≪ a` the kernel is logarithmic, `V ∝ ln(r) / (σ t)`, and `σ = k/R` from the half-space `k` is the wrong scale.
Fix: put `Z_contact(ω)` and `C_stray` in the residual, build the Fisher matrix on that full `θ`, and switch the kernel when `a/t > ~1`.

## Highest-leverage co-optimization

`PlantGate.utility` (`formal/PlantGate.lean:196-197`, same lines in `formal/tests/oracle.py:98-100`) is
`P · COP_loop + (P − P_passive) + (aux + other) · COP_loop`.
Capture, wall U-value, and PCM do not appear. The loop can therefore only raise the objective by lowering the scheduler floor and the outage shed (`objective` at `:204-214`). Twelve 20-minute outages at 30% shed are about **1.4 kW average** of lost IT. The air stream those genes do not see is `Q_air = (1−α) P_it = 1.5 MW` at `α = 0.85`. At an 11 K aisle rise that is about **113 m³/s**. At 1 kPa and fan efficiency 0.7,
`P_fan = ṁ Δp / η ≈ 0.16 MW`,
about 30% of the 0.54 MW cooling electric budget, scaling as `(1−α)³` if the duct stays fixed. Structural utilisations are frozen on purpose (`optifab/verify.py:811-812`), and `gate` (`PlantGate.lean:59`) rejects any move whose L2 distance exceeds the headroom, including a move that only **reduces** punching utilization.

Wire one chain into `utility` and into the margin vector:

- `COP(T_a)` from defect 5, and `P_fan(α) + P_pump(Q_reject, ΔT)` from the affinity law, inside `utility`.
- Recompute punching `V_u`, arch `H`, and venturi harvest from the same `α` and rack kPa, and replace the L2 ball with the box `u_i ≤ 1`.

That is the per-watt term (fan plus Carnot collapse) and the per-kg term (roof plant is 7.5 kPa of `H = w L²/(8f)`, and the floor is the mass and the 0.801 punching margin) in one design vector. The current search spends its budget on a 1.4 kW outage term while a 160 kW fan term and the binding structural margin sit in constants.
