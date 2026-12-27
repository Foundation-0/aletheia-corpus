# ColdChainCert-Q

This Python package checks how long a model solar refrigerator keeps its payload within [2, 8]°C during a solar outage. Engineers can replay four proofs with exact fractions and integers.

The guarded design holds for 1797/16 hours against a standard ice bank limit of 189/4 hours over the uncertainty box. Its 60269/30 Wh budget at the warmest allowed start gives a ceiling of 4259/32 hours and a ratio of 3594/4259. See [Findings](FINDINGS.md) for the scenarios and limits.

## Reproduce the checks
Run from this directory on Linux with Python 3.14 and the standard library. The mutation suite uses forked workers.

```bash
set -e
sha256sum -c SHA256SUMS
for flags in '-I -B' '-I -O -B' '-I -B -W error'
do
    python3 $flags verify_coldchain_certs.py
    python3 $flags verify_coldchain_certs.py --no-pins
    python3 $flags mutation_tests.py
    output=$(mktemp -d)
    python3 $flags coldchain_engine.py "$output"
    diff -r certs "$output"
done
```

The verifier runs independently of the engine. It checks each payload against its embedded hash and a fixed release hash. `--no-pins` skips only the release hash. The SHA-256 of the four complete files concatenated in numerical order is `3ab54e9baee0c6b0c79f02f9a8db5209f869c726292e2c97d0a7fe735fefb8fa`. Pinned output hashes to `fd23c18702c09c9229c23ec4a4b0d3076d339d3b6e06696454e0edbe188dcb66`.

Expect 165 tubes, 144393 steps and 433179 differential inequalities. All 697 distinct certificate edits have specified rejection reasons in both modes. The suite detects 41 checker faults separately, giving 738/738 in total. The control panel has 9 positive and 16 negative cases without pins.

## How the proof works

The three states are bank energy and wall energy in Wh, and payload temperature in °C. The blackout starts at 17:00. Initial bounds are [0, 10] Wh, [-5, 180] Wh and [24/5, 67/10]°C. The standard sweep allows [0, 40] Wh in the bank and [2, 8]°C at both wall and payload.

Ambient temperature varies linearly between 10, 5, 21, 43, 31 and 10°C at hours 0, 5, 9, 14, 18 and 24. The 27 cells split the offset [-3, 3]°C, heat leak multiplier [1, 23/20] and door multiplier [4/5, 6/5] into thirds. Openings at hours 8, 9, 10, 11, 13, 14, 15 and 16 each add 24 W for 1/4 hour before scaling.

During melting, energy changes at constant temperature. The ice layer's resistance rises linearly to four times its solid value. The verifier bounds both phases and every intermediate fraction. A tube is a quadratic bound on each state per step. The verifier checks all 1306233 Bernstein coefficients of the error bounds, including the cubic solar term. Their signs bound the error over each entire step.

At contact, increasing a neighbouring state can only raise the heat input. For the wall this uses its checked temperature of at least 0°C. Comparison therefore bounds the continuous solution between the curves, including between samples. Repeating the sunny lower bound covers darker days because reduced cooling raises the bank's energy rate.

The energy ceiling uses the hottest corner. While all heat paths end at nodes no warmer than 8°C, heat enters at least as fast as 161/200 W/K times the ambient excess over 8°C, plus door heat. The first 1/64-hour grid point exceeding the budget is excluded. A payload limit alone cannot impose this condition on other refrigerators.

These proofs apply to the specified thermal model. Hardware performance and vaccine stability require separate evidence.
