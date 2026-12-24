# LPI-239 | Tidepool v2.2 pilot
**NO_GO_WITH_NEXT_PEEL** | Final_95 | 30 s cap, seed 23901 | Self-test 68/68, W4 parity 16/16 per arm, 98,688 scalars, 56,832 B, WEIGHTS=0.
| Gate | Result | Measured |
|---|---|---|
| G1 | PASS | 27461.31/s, 2.755%, 0.903 ms, rate/AR 1.0387 |
| G2 | FAIL | BPB 4.846770, AR 2.578578, MDLM 5.582165; acc16 0.239746, acc32 0.143311 |
| G3 | PASS | erank 36.37380, PR 23.03910 |
| G4 | FAIL | KL 0.005752846, limit <0.004727; W4 delta BPB +0.000314822 |
| G5 | FAIL | cert2 95, early cert 579/579, flips 0, speed 1.0159x, cert acc 0.282383 |
| G6 | PASS | random 0.008895035, central 0.015978105, limit <0.018083 |
Binary SHA-256 `57191f7c66d702909adf6bd60af386c8f9071f9bb78fd72b7b412b0ec29a0d73`
Aggregate JSON SHA-256 `06b4ad8b659d0409fbc31cf051965490f718d6ba61ccc3f1eaa210bbff0e719c` | Report SHA-256 `69a2aeaa3d7ed72c42c96c6ce2cdacca56fc9b25492e96ca840cfbca307056b7`
