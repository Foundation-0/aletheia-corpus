# BatteryCert-Q findings

In this lumped battery model, the linear approximation stays below onset while the nonlinear cell reaches runaway. The parameters are illustrative. The model gives no safety rating for a physical battery.

## Linear and nonlinear heating

At 35 C ambient, with 11 W of abuse heat and cooling reduced to 0.2 W/K, the fresh tangent model stays below 359.817 K. The nonlinear cell passes 363.15 K by 67,455 s and reaches 523.15 K by 103,491 s.

Once this trajectory reaches 430 K, removing abuse heat and restoring cooling to 8 W/K cannot prevent runaway. Heating stays at least 0.098 K/s through runaway. The lower bound at 523.15 K is 138 K/s.

## Safe basin and cooling outage

With ambient 15 to 40 C, cooling 6 to 10 W/K, input 0 to 200 W and a start from 15 to 80 C, the cell stays at or below 80 C. This leaves 10 K to onset.

The outage study uses separate fixed data. Ambient is 35 C, heat is 60 W and cooling falls from 8 to 0.2 W/K. The cell starts at 315.65 K.

| Outage duration | Guarantee |
| --- | --- |
| Up to 4,741 s | Temperature stays below onset, including after restoration. |
| From 4,742 s | The cell crosses onset during the outage. |
| Up to 7,440.5 s | Temperature stays below 420.86 K and returns to 323.15 K or below. |
| From 7,445.5 s | Runaway follows within 647 s of the 7,445.5 s mark, even with cooling restored. |

The recovery and runaway guarantees leave 5 s unresolved, about 0.067% of 7,440.5 s. Recovery describes temperature alone. The model cannot determine physical damage.

## Four-cell pack

At 8 W/K gap conductance, a 3 MJ deposit in cell 1 drives cell 2 past onset by 115 s and to runaway by 332 s at the tested baseline.

At 0.15 to 0.20 W/K, cells 2 to 4 stay below 341.20 K, leaving 16.95 K to the 358.15 K limit. The stress range of 0 to 0.27 W/K raises the maximum conductance by 35%. It gives a ceiling of 356.57 K and a margin of 1.58 K.

Both bounds cover every nonnegative measurable release rate in cell 1 with total energy at most 3.6 MJ, even without a peak power limit. They assume constant ambient and the input ranges in [THEOREMS.md](THEOREMS.md), section 6. The model omits venting, flames and internal hot spots.

## Verification

The checker accepted five certificates and the pack comparison. Independent arithmetic tests replayed 1,841 tube steps. All 231 mutations failed with digest pins enabled and again with pins disabled. The 462 mutation runs had zero false accepts, crashes or unexpected verdicts.

The JSON report was byte-identical in isolated, optimized and warnings-as-errors runs. Its SHA-256 was `ea2fbc5d30c65c066864230c2d4d103c5d84e03e21a436654de57ce2070363da`.
