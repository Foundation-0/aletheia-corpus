# How much current can a cracked solid electrolyte carry?

**PARTIAL.** The model reproduces the reported current estimates. A thinner plate, a crack between the tested depths or a different pulse can change the conclusion. No cells were built.

The table gives the smaller of the plating and stripping estimates in mA/cm² at the best modelled stack pressure. It uses half-plane fracture mechanics and ten crack depths from 0.5 to 20 µm. The numbers describe those calculations. They cannot establish safe operating currents.

| Design | LLZO 20 °C | 40 °C | 60 °C | LPSCl 20 °C | 40 °C | 60 °C |
|:--|--:|--:|--:|--:|--:|--:|
| Bare ceramic | 2.46 | 6.05 | 13.34 | 0.42 | 1.05 | 2.35 |
| Soft layer, 5 Ω cm² | 1.20 | 2.94 | 6.47 | 0.24 | 0.59 | 1.31 |
| Low-resistance contact, 1 Ω cm² | 3.14 | 7.72 | 17.04 | 1.30 | 3.34 | 7.61 |
| Uniform compressed skin | 4.24 | 10.35 | 22.72 | 4.84 | 11.73 | 25.61 |
| Graded skin, same integrated compression | 5.01 | 12.22 | 26.79 | 5.01 | 12.14 | 26.48 |
| Graded skin sized for 10, plus contact | 10.02 | 24.37 | 53.30 | 10.02 | 24.46 | 53.72 |

## What the skins cost

At 20 °C, sizing for 5 mA/cm² takes 13.45 MPa of stack pressure. Peak compression reaches 223 MPa in LLZO and 258 MPa in LPSCl. Uniform skins need 43.0% and 3.47% more integrated compression. The LLZO skin sized for 10 with a better contact peaks at 417 MPa.

The 5 mA/cm² skins pull the middle of a 0.5 mm plate into 6.57 and 19.49 MPa of tension. At 0.1 mm the values rise to 50.40 and 149.43 MPa. For a buried LPSCl slit 1.5 µm long, the idealised stress intensity is 0.22938 MPa√m, just below the assumed 0.23.

## Where the estimates fail

- At two untested LPSCl depths, 0.254 and 1.084 µm, the plating estimates fall to 4.960 and 9.996 mA/cm² for the respective designs. Finite plate width also erodes shielding margins.

- The pressure proof needs a comparison condition. Of 216 runs, 110 showed some widening. Refinement changed 18 classifications. A constructed widening channel exceeds the bound in the broader model.

- Five LLZO pulses raised peak loading by 5% to 111% at equal mean current. A 0.1 s LPSCl waveform with a reverse phase lowered it by about 1.5% in a periodic calculation. The model omits fatigue and void growth during cycling.

- The stripping estimates at 3 and 7 MPa are 0.303 and 1.462 mA/cm². The corresponding measurements were 0.2 and 1.0. The model overpredicts both.

[Audit and evidence](AUDIT_FINDINGS.md) · [Inputs and reproduction](README.md) · [Proofs and limits](THEOREM_AND_LEAN_BLUEPRINT.md)
