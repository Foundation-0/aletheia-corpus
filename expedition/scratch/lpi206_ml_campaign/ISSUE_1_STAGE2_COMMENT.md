Stage-2 neural experiments and the four-test surprise analysis are in PR #3. The native C++20 audit reproduces 6 PASS / 1 FAIL over five training seeds, with zero scan parity differences and zero train/test overlap.

- Discrete violations fall 51.80% against irreversible decoding and 63.39% against matched random resets. The valve skips 40.94% of head evaluations.

- The committed-token churn gate still fails at 3,155 versus 601.8 flips per seed. The replay partitions Full's flips into 5,916 repairs, 4,068 neutral events and 5,791 regressions.

- Flow MSE at NFE 8 falls 29.84%. Normalized Jacobian skew falls, while equal-arc turning rises.

The surprise verifier passes 537,983 exact integer/rational checks in each of three isolated modes with identical stdout. All original thresholds remain fixed. Neural chatter reduction and lower geometric turning remain open.
