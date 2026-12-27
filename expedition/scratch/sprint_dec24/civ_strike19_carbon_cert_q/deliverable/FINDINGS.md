# CarbonCert-Q findings

The six-zone model reaches at least 115.132 °C in one zone while the bed mean stays below 95 °C. Over the climate box, staging cuts heat demand by at least 27.76%. Charging for electricity reduces the guaranteed saving to 0.21%.

## 1. Hotspot and cooling

At 10,084 s the hotspot reaches at least 28783/250 °C. The mean through that time is at most 47463/500 °C. The separate one-zone model peaks at or below 45173/500 °C over 14,400 s.

The first 98 °C alarm falls in (9264, 9272] s. With air cooling the hotspot exceeds 143 °C within 204 s of the alarm. Without the sweep the peak through 9484 s is at most 49639/500 °C.

| Case | Peak temperature (°C) | Fraction of sites lost |
| --- | --- | --- |
| No sweep | ≥ 71089/500 | ≥ 109093/100000000 |
| Air sweep | ≥ 143057/1000 | ≥ 143993/100000000 |
| Inert sweep | ≤ 98079/1000 | ≤ 551/100000000 |
| Lower initial oxygen and leak | ≤ 47811/500 | ≤ 307/50000000 |

## 2. Leak sensitivity

Over 12,672 s, a leak of 99801/10000000 s⁻¹ gives a peak ≤ 5221/50 °C and loss ≤ 1973/100000000. At 10019/1000000 s⁻¹ the peak is ≥ 146883/1000 °C and loss ≥ 53277/50000000. The relative width is 389/100190 (3890/10019% of the higher rate), below 1/256.

## 3. Climate coverage and energy

All 50 cells pass. Their volume totals 9/50000 with 105 matched internal faces. Heat savings have lower bounds from 347/1250 (27.76%) to 2029/5000 (40.58%). Each cell saves at least 823/500 GJ of heat per tonne of CO₂. The equivalent saving is at least 21/10000 (0.21%).

The staged peak is ≤ 11707/125 °C and loss ≤ 31/1000000000 per cycle. Dry purity is ≥ 9637/10000 (96.37%) and net yield ≥ 6733/10000 mol CO₂ per kg of sorbent.

## 4. Energy floor

Across 3,000 design boxes, the minimum floor is 4881/1000 GJ equivalent per tonne of CO₂. Separation alone requires ≥ 1047/2500 GJ of work per tonne. Ratios of staged upper bounds to local floors range from 7382/4965 to 10039/4985. The largest difference is 2527/500 GJ equivalent per tonne.

## Reproduction

The verifier accepted four certificates over 12,951 + 4,834 + 21,308 = 39,093 time steps. All three Python modes agreed. Both pinned and unpinned checks rejected 501/501 mutations (100%), including eight engine faults. All 16 verifier controls and five JSON checks passed. Regeneration matched all five JSON files. `SHA256SUMS` covers 11 files.
