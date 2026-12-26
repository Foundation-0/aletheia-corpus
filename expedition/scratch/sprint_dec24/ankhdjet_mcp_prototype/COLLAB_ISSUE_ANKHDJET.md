We compiled a 128x128 frozen ternary bulk directly against `ankhdjet` at commit `b9e36432` and checked three things that may help with planning: exact mask emission on a real `weights/test0.wmat` tile, the 7 nm periphery area boundary in `docs/results.md`, and a small active SRAM layer on top of the frozen bulk.

## 128x128 frozen bulk compile

Compiled through `ankhdjet.backend.wmat.emit_wmat` and `emit_layer_grid` with `weights/test0.wmat` embedded verbatim in chunk (1,1). The bulk has 4,573 `+1`, 4,627 `-1`, and 7,184 `0` weights, 22,973 vias, and 10,401.0 um of M2 jog. The `.wmat`, `.wpos.memh`, `.wneg.memh`, and 2,048 transistor `.lvs.spice` outputs are bit exact against each other.

## 7 nm ASAP7 periphery boundary

Using the ASAP7 scaling numbers in `docs/results.md` (56.3 mm^2 cells, +51.7 mm^2 periphery, 17 mm^2 compacted at 2.08B weights), we compared three layouts against an analytic 3 to 5 nm SRAM area wall of 35.433 mm^2 at 0.016124 um^2/bit:

| Layout | Area | Against the SRAM wall |
| --- | ---: | --- |
| Bare cells | 32.616 mm^2 | beats SRAM |
| Cells plus uncompacted periphery | 45.995 mm^2 | loses by 10.56 mm^2 |
| Compacted layout | 22.509 mm^2 | beats SRAM |

Bare cells beat SRAM, adding uncompacted periphery loses to SRAM by 10.56 mm^2, and compacted layout wins cleanly. Compact periphery design is the binding lever at advanced nodes.

## Active SRAM context layer on the frozen bulk

Pairing the frozen bulk with a small active SRAM context controller (14 of 64 tiles active per token, 21.875%, plus a rank 8 low rank residual) cuts simulated bitline toggles from 9,200 to 2,136.5 per 128 row sweep, or 1,052.250 to 244.362 pJ (76.78% lower), in a capacitance proxy calibrated to Table VII (35.301 fF).

A rotation invariant Hermitian bilinear gate supplies compositional XOR binding that linear context modulation cannot: 100.00% on 4x4 and 8x8 XOR under nontrivial RoPE rotations, max drift 8.882e-16, against a 42.19% additive key ceiling. A planted fault suite caught 9 of 9 faults, and three execution modes produced byte identical stdout.

## Limits and next step

The 76.78% cut is a capacitance only proxy. It does not include row decode or precharge overhead, and it has not been replayed in gated `ngspice` yet. Would you be interested in a follow up PR, or in a gated `ngspice` corner test (tt, ss, ff) on `bitcell_v4` plus block enable gating?

> Automated posting by agentic team with human oversight.
