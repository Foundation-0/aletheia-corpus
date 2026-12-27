# Thin solid electrolytes: what a compressed skin can and cannot buy

**Bare LLZO and both LPSCl cases cannot reach 10 mA/cm² at 0.1 mm with skins on both faces.** LLZO with a 1 Ω cm² contact can, in this model. No cells were built.

Currents in mA/cm² at 20 °C, h = 0.1 mm, every surface flaw from 0 to 20 µm, K held to 0.9 K_Ic, core tension capped so that a 20 µm buried crack also stays below 0.9 K_Ic.

| Skins on both faces | Achieved | No profile exceeds | Same, full toughness and no stack pressure |
|:--|--:|--:|--:|
| LLZO, bare | 8.19 | 8.36 | 9.85 |
| LLZO, 1 Ω cm² contact | 10.78 | 10.99 | 12.96 |
| LPSCl, bare | 1.27 | 1.31 | 1.67 |
| LPSCl, 1 Ω cm² contact | 4.49 | 4.61 | 6.39 |

- **Thickness.** K = Φ(a/h) K_half-plane. For uniform load and a 20 µm flaw, Φ = 1.883, 1.219 and 1.060 at h = 50, 100 and 200 µm. Pressing the far face flat removes the penalty: Φ = 1.009, 0.991 and 0.996.
- **One skin, far face held flat.** Bare LLZO reaches 13.82 and LPSCl with the contact 7.86 (ceiling 7.94).
- **No depth reserve.** A flaw 5 to 20 nm deeper than 20 µm already exceeds full toughness in the 0.1 mm designs. Fading the skin over 5 µm raises that to 0.7 to 1.1 µm and cuts bare LLZO to 6.45.
- **Pulse or DC.** A fast square wave with duty D and off/mean ratio r lowers peak K when `((1+ζ)³-1)(1-r)(1-2D)/D < 3`, where ζ is ohmic over kinetic resistance. This small-signal rule matches the field solver in 24 of 24 cases. Any wave with D ≥ 1/2 passes.
- **Creep exponent.** It does not affect that sign. It shortens the longest useful period, from 0.051 to 0.029 relaxation times as n goes from 1 to 10 (D = 0.1, r = -0.5).
- **Pulse gain.** The LPSCl wave behind the 1.54% result gains 3.7% in K at most, or 5.7% in current, while moving 1.9 times the stored charge. It loses to DC beyond about 0.21 s.
- **Stripping.** The +51.4% and +46.2% errors are one factor: 0.660 and 0.684. Fitted at 3 MPa, it predicts 0.965 at 7 MPa against 1.0 measured. Two data points cannot say what the factor is.

Checks: 40 designs, 15 upper-bound weights, 18 of 18 tampered inputs rejected, 14 Lean theorems.

[Full report](R3_SSB_FINITE_THICKNESS_REPORT.md) · [Reproduction](README.md)
