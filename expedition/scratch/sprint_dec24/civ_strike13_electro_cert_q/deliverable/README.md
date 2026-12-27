# ElectroCert-Q

Exact-rational safety certificates for hydrogen crossover in water electrolyzers. At low load an electrolyzer makes little oxygen but hydrogen still leaks through the membrane, so the anode gas drifts toward the 4% flammability limit. This package proves four statements about that process in a lumped dynamic model and lets you check them independently. Results and limitations are in `FINDINGS.md`, the mathematics in `METHODS.md`.

## Contents
| File | Purpose |
|---|---|
| `verify_electro_certs.py` | Independent checker. This is the only file you need to trust. |
| `certs/*.json` | The four certificates. All numbers are strings holding exact fractions. |
| `electro_engine.py` | Generator (untrusted). |
| `mutation_tests.py` | 636 forged certificates and 31 controls. |
| `run_all.py` | Audit, rebuild, all tests in three interpreter modes. |
| `SHA256SUMS` | Checksums of every other file. |

## Reproduce
Python 3 standard library only, no GPU. Developed on Python 3.14 on Linux. Run from this directory.
```
sha256sum -c SHA256SUMS
python3 -I -B verify_electro_certs.py              # checker, about 1 s
python3 -I -B verify_electro_certs.py --unpinned   # same, without the hash pins
python3 -I -B mutation_tests.py                    # under a minute on 12 workers
python3 -I -B run_all.py                           # everything, about 2 minutes on 16 cores
python3 -I -B electro_engine.py OUTPUT_DIR         # rebuild the certificates
python3 -I -B electro_engine.py --search           # recompute the critical values
```
The checker prints `ACCEPT` for each certificate, then
```
TOTAL checks=51652 pins=on
DIGEST e75918bb475734ed3ab0917f2f1808034c217601cc8b9fbf0906d490ad726c14
```
The digest is the same with `-I -B`, `-I -O -B` and `-I -B -W error`.

## Headline numbers
| Quantity | Exact value | Decimal |
|---|---|---|
| Peak H2 fraction missed by the static curve (cert 1) | at least 27757/500000 | 5.5514% |
| Static curve on the same path (cert 1) | at most 17/2000 | 0.85% |
| Membrane thickness, survives / breaches (cert 2) | 163269/10000000 cm / 40817/2500000 cm | 163.269 / 163.268 um |
| Safe minimum current, static floor (cert 3) | at least 297453/500000 | 0.594906 A/cm2 |
| Safe minimum current, controlled (cert 3) | 37/200 | 0.185 A/cm2 |
| Turndown improvement (cert 3) | at least 689/1000 | 68.9% |
| Earliest 2% / 4% after recombiner loss (cert 4) | 4327/250 s / 88733/1000 s | 17.308 / 88.733 s |
| Last safe venting delay for 2% / 4% (cert 4) | 139/50 s / 2142/25 s | 2.78 / 85.68 s |

## Scope
The model treats the anode gas as one mixed volume with representative parameters. It does not resolve spatial gradients, local hotspots or pressure-swing gas cleaning, and it has not been compared with plant data. Read the limitations in `FINDINGS.md` before drawing any conclusion about real equipment.
