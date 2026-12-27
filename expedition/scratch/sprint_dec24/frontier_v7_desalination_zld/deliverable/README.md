# How much work does it take to concentrate brine?

This model lets desalination engineers compare reverse osmosis (RO) and mechanical vapour recompression (MVR) for a 35 g/L sodium chloride feed. At 250 g/L the outlet is still liquid. A zero liquid discharge plant would need further treatment and a solids balance.

[Findings](FINDINGS.md) gives energy use, product salinity and membrane area for six designs. The lowest energy use below the area limit is 3.2432 kWh per m³ of product. The comparison changes if the products have to contain the same amount of salt.

## Why the return stream matters

A porous membrane separates two streams. Water crosses more readily when the other side already contains salt. In osmotically assisted reverse osmosis (OARO), a saline stream called the sweep carries that water away. The diluted sweep has to go somewhere. Returning it to a much saltier or fresher stream wastes part of the work already done.

The tapered column withdraws part of the sweep between sections. It returns each portion where the pressurised feed or batch tank has the same salt concentration when possible. The remaining streams mix at the start of the cycle. The solver charges for mixing, pressure changes, a 5% retained inventory and 5% downtime. It assumes ideal scheduling and storage between batch and continuous operation.

## Reproduction

Run these commands in this directory. The tested scientific environment has Python 3.12, NumPy 2.5.5, SciPy 1.18.1 and SymPy 1.14.0. The runner uses the active interpreter if the packages are available. Otherwise it looks for the existing `~/.venvs/aletheia-gpu` environment. It installs nothing.

```sh
python3 -I -B run_all.py
python3 -I -O -B run_all.py
python3 -I -B -W error -m py_compile *.py
sha256sum -c SHA256SUMS
```

Both modes propagate the optimisation level to every child process. They rebuild six JSON outputs in temporary storage and compare the values, types and structure with the copies here. `--keep` replaces those outputs after all checks pass. Explicit compilation can create a local `__pycache__`, which is outside the manifest.

The standalone audit reads the saved data. The last command below also compiles the Lean file in temporary storage and replays it with `leanchecker --fresh`. The tested version is Lean 4.37.1. Only Lean's core modules are required.

```sh
python3 -I -B r2_adversarial_audit.py . /tmp/desalination-audit.json
python3 -I -B run_all.py --lean
```

## Evidence and checks

| File | What it records |
|:--|:--|
| `architectures.json` | Fixed settings for 47 cases, including six main designs. The runner repeats the simulations without searching for new settings. |
| `coupled_oaro_zld_solver.py` | Local salt and water transport, channel pressure losses, batch cycle, recycle flows and MVR. |
| `profiles.json` | Inlet and outlet flows, machine duties, module trajectories and 13 loss terms for each main design. |
| `benchmark_results.json` | Grid changes, resource limits, changes to the column design and separate designs for different membrane conditions. `within_area_limit` marks feasibility on area. `all_checks` covers numerical consistency. |
| `nacl.json` | Solver outputs at each integer concentration from 1 through 250 g/L. Each row gives g/L, molality, osmotic coefficient, mean ionic activity coefficient, pressure in Pa, salt potential in J/mol and Gibbs energy in J/kg water. |
| `second_law_icp_theory.py` and `theory_results.json` | 32 algebraic, rational and numerical checks plus six checks of the corrected film and support calculation. |
| `independent_thermo_verifier.py` and `verification_results.json` | Flux residuals, spatial integration, a boundary value solve and ten negative controls. |
| `r2_adversarial_audit.py` and `r2_audit_results.json` | Independent activity calculation, full hybrid solves, direct profile integration, 21 controls, eight operating conditions and the comparison at equal salinity. |
| `original_case.json` | The archived minimum-energy profile and the four failures in the original verification report. |
| `DesalinationSecondLaw.lean` and [derivation](THEOREM_AND_LEAN_BLUEPRINT.md) | Fourteen rational results, three supporting lemmas and the assumptions connecting them to transport. The audit includes counterexamples to two stronger claims. |

The archived report failed area and water quadrature for both tapered designs. Repeating its verifier with the supplied source passed on the same profiles. The original runner never compared that report. On the archived winner, integrating water flux over each segment gives a maximum difference of 6.0 × 10⁻⁷ kg/s from the recorded flow change.

The revised solver doubles the main grid from 96 to 192 nominal intervals and the axial batch mesh from 8 to 16. It counts the volume occupied by dissolved salt in the emerging RO solution. The original 8.501005 setting exceeds the area limit on both meshes. A separate case raises this setting to 8.51 litres per square metre per hour (LMH).

`r2_adversarial_audit.py` imports no other project code. It integrates the stored fluxes against area using quintic splines. It also solves the column equations in log molality, adjusts the two end pressures, integrates the batch channels and inserts each return at its own concentration. It calculates each loss independently, including the work destroyed by mixing.

The global water and salt checks require relative errors below 10⁻¹⁰. On the current meshes the direct segment checks allow 3 × 10⁻⁸ kg/s water and 2 × 10⁻⁹ mol/s salt. Direct errors in layer losses and net hydraulics must stay below 10⁻⁸ kWh/m³. The pressure check allows 0.001 Pa of numerical error at 75 bar. The archived mesh has separate tolerances.

In the audit, `continuous_bounds` and `batch_axial_bounds` give the largest relative water and salt law errors, peak molality and lowest local dissipation in W/m², in that order. The minimum local term excludes channel friction. All 21 controls must fail on the named rule, including a transfer between loss categories that leaves total energy unchanged.

### Equal product salinity

The `matched_duty` calculation gives each lower-salinity design a free bypass of the NaCl feed to match 0.815893 g/L product. For feed, product and target concentrations `f, p, t`, the added volume per unit product is `(t-p)/(f-t)`. The comparison charges the Gibbs loss of blending and checks equal recovery and reversible work. The NaCl balance cannot establish drinking water quality.

## Sensitivity at the revised settings

The model holds withdrawal fractions, tap compositions and the batch flux setting fixed. It solves again for the membrane area needed to reach the specified concentration. Values above 14 mean that an installation with that limit cannot deliver the modelled duty at those settings. The batch RO and MVR comparison uses the same changes to membrane and pump properties.

| Condition | Hybrid kWh/m³ | Membrane m² per m³/day | Product g/L | Batch RO + MVR kWh/m³ |
|:--|--:|--:|--:|--:|
| 25 °C, nominal | 3.2432 | 13.996 | 0.816 | 7.8471 |
| Support parameter 800 µm | 3.2895 | 18.737 | 0.818 | 7.8471 |
| Support parameter 1,200 µm | 3.3363 | 23.622 | 0.821 | 7.8471 |
| Salt permeability 0.20 LMH | 3.2323 | 13.427 | 1.559 | 7.7488 |
| Pump efficiency 75% | 3.6523 | 13.996 | 0.816 | 8.0214 |
| 15 °C | 3.1919 | 12.768 | 0.775 | 7.8209 |
| 35 °C | 3.2941 | 15.550 | 0.877 | 7.8698 |
| Combined fouling | 3.3740 | 15.575 | 1.334 | 7.8752 |

The support parameter measures resistance to diffusion inside the membrane. The nominal value is 400 µm. Combined fouling lowers water permeability and film transfer by 30% and raises salt permeability by 50%. There is no model of deposit growth or cleaning. The temperature tests vary the thermal energy factor RT while holding activity coefficients, transport properties and the evaporator settings fixed.

## Thermodynamics and scaling

The model uses constant partial molar volumes of 18.07 and 20.0 cm³/mol for water and NaCl. The interaction coefficients 0.0765, 0.2664 and 0.00127 match [Pitzer and Mayorga (1973)](https://doi.org/10.1021/j100638a009) as tabulated in [Rose, Table B.5](https://d-nb.info/1007326573/34#page=93). The audit obtains salt activity from Gibbs-Duhem and integrates pressure over the volume of water removed.

[Archer (1992)](https://www.nist.gov/system/files/documents/srd/jpcrd440.pdf) uses an extended equation. The audit uses the 25 °C coefficients from [Clegg, Rard and Miller, Tables 1 to 3](https://digital.library.unt.edu/ark%3A/67531/metadc1411400/m2/1/high_res_d/15016851.pdf). In this convention both C terms multiply twice the squared molality.

Across 250 points, the largest relative differences from the Archer calculation are 0.290% for pressure, 0.695% for mean ionic activity coefficient and 0.035% for water activity. A 0.1% agreement claim fails. With identical volume assumptions the pure-water minima are 1.94423 and 1.94807 kWh/m³ respectively.

The [PHREEQC mineral data](https://github.com/phreeqc-dev/phreeqc3/blob/master/database/pitzer.dat) give 25 °C reference log₁₀ equilibrium constants of 1.57 for halite and −4.58 for gypsum. Halite at 6.095 mol/kg lies beyond the [6 mol/kg fit](https://www.sci.hyogo-u.ac.jp/yshibue/Pitzer%20equation141101.pdf#page=63). At 250 g/L the molality is 4.692 and the halite saturation index is −0.376.

Gypsum reaches equilibrium when `aCa × aSO₄ × aw² = 10^(-4.58)`. At the final NaCl water activity the calcium and sulphate activity product must stay below 3.90 × 10⁻⁵ to remain undersaturated. Real seawater requires measured ion composition and a mixed-electrolyte calculation. This screen cannot predict when crystals form.

The MVR estimate uses a 4 K approach at 373.15 K, 75% compressor efficiency and a heat transfer coefficient of 2,500 W/(m² K). It reuses the 25 °C activity curve. The thermal penalty is equivalent to 241.21 bar. The calculation excludes pretreatment, storage losses, finishing the product and crystallisation.

## Prior work and scope

N0 denotes a published mechanism. N1 denotes a specific combination or numerical comparison tested here, with no claim of priority.

| Scope | Contribution |
|:--|:--|
| N0 | [Bartholomew et al. (2017), OARO](https://doi.org/10.1016/j.desal.2017.04.012) use a saline sweep to reduce the osmotic pressure difference. |
| N0 | [Chen and Yip (2018), COMRO](https://doi.org/10.1021/acs.est.7b05774) cascade countercurrent stages in osmotically mediated RO. |
| N0 | [Wang et al. (2020), LSRRO](https://doi.org/10.1016/j.watres.2019.115317) use membranes that deliberately reject less salt in staged RO. |
| N1 | The test here combines a batch tank, a tapered sweep, returns at matched concentrations and optional MVR. The reference cascade uses one sweep ratio. The results do not rank published COMRO or LSRRO designs. |
