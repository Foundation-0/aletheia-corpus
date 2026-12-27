# ElectroCert-Q

ElectroCert-Q checks four mathematical proofs about hydrogen crossing into the oxygen compartment of a PEM water electrolyzer. It lets engineers and reviewers inspect when a model reaches 2% or 4% hydrogen and how a pressure controller changes the minimum load. The thresholds and plant data are model inputs.

## Reproduce

The package uses the Python standard library and runs on the CPU. The tests use Linux process forking. The audit used CPython 3.14.8. Run these commands from this directory.

```sh
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_electro_certs.py
python3 -I -B verify_electro_certs.py --unpinned
python3 -I -B mutation_tests.py
python3 -I -B run_all.py
```

The checker reads the four files in `certs/`. Each number is a string in lowest terms. With pins enabled, the checker first compares each file with its expected SHA-256 hash. Both settings check the statement and the proof. The checker imports no local code and can run with just the certificates.

The pinned run prints four `ACCEPT` lines with their reports and ends with

```text
TOTAL checks=52373 pins=on
DIGEST 1340b89e5d76da85c48a57428b7180315eb87edf95da82128a37817e4a9881f9
```

Without the four pin checks the count is 52,369. The digest covers the acceptance lines and reports, including per-file counts. The full output therefore has a separate hash.

`mutation_tests.py` checks 690 distinct forgeries and 31 controls in both settings. `run_all.py` audits the sources and checksums, rebuilds the certificates, repeats the search and compares output byte for byte under `-I -B`, `-I -O -B` and `-I -B -W error`.

To inspect the generator's results separately, use a fresh output directory.

```sh
python3 -I -B electro_engine.py OUTPUT_DIR
python3 -I -B verify_electro_certs.py OUTPUT_DIR
python3 -I -B electro_engine.py --search
```

## Reading the bounds

| Quantity | Exact bound or bracket | Decimal |
|---|---|---|
| Static curve and linear model, certificate 1 | At most 17/2000 and 81/10000 | 0.85% and 0.81% |
| Nonlinear peak, certificate 1 | [27757/500000, 5553/100000] | 5.5514% to 5.553% |
| Thickness that avoids / triggers the trip, certificate 2 | 163269/10000000 cm / 40817/2500000 cm | 163.269 / 163.268 µm |
| Full-pressure minimum, certificate 3 | (297453/500000, 594909/1000000] | (0.594906, 0.594909] A/cm² |
| Controlled minimum request, certificate 3 | 37/200 | 0.185 A/cm² |
| Reduction in minimum current, certificate 3 | At least 689/1000 | 68.9% |
| Earliest 2% crossing without venting, certificate 4 | (4327/250, 17309/1000] s | (17.308, 17.309] s |
| Earliest 4% crossing without venting, certificate 4 | (88733/1000, 44367/500] s | (88.733, 88.734] s |
| Vent delay that guarantees less than 2% / delay that can fail | 139/50 s / 279/100 s | 2.78 / 2.79 s |
| Vent delay that guarantees less than 4% / delay that can fail | 2142/25 s / 8569/100 s | 85.68 / 85.69 s |

`FINDINGS.md` gives the conditions for each result. `METHODS.md` explains the equations and proof checks. The model averages the anode gas over one volume. It cannot rule out local hotspots and has no validation against operating equipment.
