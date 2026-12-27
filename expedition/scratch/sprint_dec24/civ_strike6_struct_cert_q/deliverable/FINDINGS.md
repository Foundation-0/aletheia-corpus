# StructCert-Q findings

## Seismic response

The survival certificate covers all time from the unit ellipsoid, including rest. With ground acceleration bounded by 189/250 m/s² and all 16 parameter corners checked, base displacement stays below 0.50 m and drift below 0.050 m. The collapse threshold is 0.100 m.

A different building starts at rest under a 1.6 s pulse with peak acceleration 2 m/s². Its collapse threshold is 0.150 m.

| Model | Absolute drift |
|---|---|
| Linear without P-Delta | At most 0.098725 m for all time |
| Linear with P-Delta | At most 0.110313 m for all time |
| Nonlinear with P-Delta and softening | Above 0.300 m at 1.10 s |

## Falling block

For a 30 m drop, timing error up to 0.175 s and eccentricity up to 0.275 m in either direction give tilt at most 0.098910 rad. The roof point travels at most 2.9673 m sideways within the 3 m clearance.

For a full positive hold lasting 0.186 to 0.198 s and positive eccentricity 0.292 to 0.310 m, tilt reaches at least 0.100097 rad before impact by 2.806 s. It keeps increasing until impact or 1 rad. The gaps from the safe limits to the lower edges are 0.011 s and 0.017 m.

## Bridge deck

The full initial box is certified through 38 m/s bare and 47.5 m/s with the tuned mass damper, a 25% increase. The covers have 11 and 21 cells respectively. The bare local exponential stability threshold lies strictly between 39.231934 and 39.231935 m/s. The damped ceiling exceeds it by more than 21.074833%.

From the specified start, the bare torsional rate exceeds 0.04 rad/s in magnitude by 32,768 s at 40 m/s. This conservative deadline follows from an energy inequality. At 70 m/s the flow tube proves a magnitude above 0.05 rad/s at 269/8 s (33.625 s).

## Verification

All four proofs passed, including 1,205 continuous steps. All 132 mutations were rejected with zero false accepts and zero crashes. The separate replay checked 1,860 leading minors in 347 matrices. The manifest covers 11 files.

All three interpreter modes produced the same JSON bytes with SHA-256
`0db96d12df580519d0201668b127c41c92d40c293ffad4c5eddfb463909ee84a`.

These bounds concern the illustrative equations only. See [scope and limitations](THEOREMS.md#5-scope-and-limitations).
