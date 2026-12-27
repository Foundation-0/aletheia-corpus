# How long the model keeps the payload between 2°C and 8°C

With no sun or battery, the guarded refrigerator holds for at least **1797/16 hours** across the full uncertainty box. The standard ice bank fails by **189/4 hours** in at least one allowed climate for every fixed bank-to-wall resistance. The guaranteed gain is at least **347/252**, or **(8675/63)%**.

## What the averages miss

* On the sunny schedule, the 24 kg ice bank gives a steady estimate of 11329783/3002704°C with the solid layer. Its final daily mean lies between 8915707421/2415919104°C and 8931140395/2415919104°C. After the bank solidifies by 29/4 hours, the payload falls below 2°C overnight by 345/16 hours. At 283/4 hours its temperature is at most 59671/32768°C.

* For 68/5 kg of ice, ignoring doors predicts 714279681280/7394255271 hours with the solid layer. With eight daily pulses the bank melts by 183/2 hours and the payload exceeds 8°C by 761/8 hours. Without pulses it stays at or below 400947/65536°C for 96 hours. Including mean door heat already cuts the steady estimate below 96 hours.

* A separate 24 kg case exceeds 8°C by 381/4 hours even though the average includes door heat. Holding the layer at its solid conductance keeps the maximum at or below 503647/65536°C for 96 hours.

## How close the passing and failing cases are

| Variable | Safe | Unsafe | Relative width |
| --- | ---: | ---: | ---: |
| Ice mass in kg, 96 hours dark | 279/20 | 348/25 | 1/464 |
| Wall resistance in K/W, 72 hours sunny | 2031/10000 | 253/1250 | 7/2024 |
| Ambient offset in °C, 120 hours dark | 179/50 | 181/50 | 2/2329 |
| Hours dark at the hottest corner | 3595/32 | 1801/16 | 7/3595 |

Widths use the smaller endpoint, with peak temperature (43°C plus offset) for the ambient case. Each pair bounds a transition. The witnesses do not locate the first crossing exactly.

## What the guarantee covers

The guard uses 19 kg of ice and 4 kg of material that melts at 11/2°C. It fits the 24 kg ice storage mass and volume limits. Both designs have total heat conductance 7/10 W/K and payload heat capacity 16 Wh/K. The gain compares worst cases over the box. In two of 27 cells the gain bound against the fixed 9/50 K/W reference is negative.

The 27 separate proofs each cover at least 897/8 hours. A finer proof over the entire box gives 1797/16 hours with payload bounds [548359/262144, 8]°C. One sunny day preserves the charged state range. Five sunny days restore it after three dark days.

## Energy limit

At the warm end of the charged range, 60269/30 Wh gives a ceiling of 4259/32 hours. The guarantee reaches **3594/4259** of that ceiling, or (359400/4259)%. At full charge the corresponding values are 67031/30 Wh, 9119/64 hours and 7188/9119. A separate idealised design achieves 118 hours against 7735/64 hours, or 7552/7735 of its ceiling.

The energy bound assumes every node receiving heat stays at or below 8°C. Separate proofs show the payload exceeds 8°C by 451/4, 473/4 and 119 hours respectively, even without that assumption. The model leaves out spatial gradients, field variation outside the box and product damage.

## Verification

The verifier checked 165 tubes, 144393 steps and 433179 differential inequalities. All 697 certificate edits failed as expected with pins on and off. The suite detected 41 checker faults, for 738/738 overall.

The verifier reports SHA-256 `3ab54e9baee0c6b0c79f02f9a8db5209f869c726292e2c97d0a7fe735fefb8fa`. The SHA-256 of its pinned output is `fd23c18702c09c9229c23ec4a4b0d3076d339d3b6e06696454e0edbe188dcb66`.
