# OptiFab-D4-Wave PR receipt

- PR [aska-physical/optifab #45](https://github.com/aska-physical/optifab/pull/45) is open from `add-d4-wave` to `main`.
- Target path `studies/d4_wave/`. Clean worktree and remote head both at `81900ca0bfa0e3b639ca13ada386ee11b299db83`.

- GitHub CI passed 14/14 checks, 7 for the PR and 7 for the push. Each included `explorer`, `bar / bar`, and Python 3.10 through 3.14.
- `sha256sum -c SHA256SUMS` passed 25/25 (exit 0).

- `verify_apros_gate.py --dupes` passed for the README, the original pre-post PR body, and the live readback (exit 0, 0 errors, 0 warnings each). The original body matches the live body byte for byte.
- Prior CPU-only isolated tests passed 58/58 in each of three modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Benchmark highlights

- Wave stability (isolated verifier, `tests/verify_all.py`). In 3,000 steps, `5pt`, `9pt-D4`, and `9pt-D4-LW` stayed below 50 at 0.999 of their respective finite-box squared Courant limits and exceeded 1e20 at 1.001. The test logs report limits of 0.5005, 0.7504, and 0.6492, respectively.

- Deleted-drift control (`results/bench3_envelope.json`). At `step_periods = 0.5`, `error` was `0.004994399426844341` with drift and `1.0298675158554388e+62` with drift deleted.

- Frequency dispersion at 10 points per wavelength (`results/bench1_table.json`). The fractional `anisotropy` was `0.008591551324152569` for `5pt` and `0.00011891858394308397` for raw `9pt-D4`. Over 20 wavelengths, worst phase error was `124.02675179130878`° for both and `2.465719587159221`° for `9pt-D4-Helmholtz`.

- For 1° of frequency-domain phase error over 20 wavelengths (`results/bench1_table.json`), the fourth-order cross required `15.74833923925561` points per wavelength and `9pt-D4-M` required `12.398427096138148`.

- Time-domain point source at 10 points per wavelength (`results/bench1_time.json`). Worst phase errors were `64.21049452778314`° for `5pt`, `34.56976382863873`° for `9pt-D4`, and `2.0174868408828526`° for `9pt-D4-LW`.

- Photonics (`results/bench2.json`). Across 160 bend and splitter designs, `9pt-D4-Helmholtz` won 31/32 grey-scale and 21/32 binary fine-grid pairs against `5pt`, and 27/32 and 14/32 against `5pt-tuned`, respectively. Counts come from the summed output powers in the JSON.

- Photonics timing (`results/bench2_timing.json`). At 12 points per wavelength, a bend field-and-gradient evaluation took `0.05945820099999999` CPU s for `5pt` and `0.06232592199999987` CPU s for `9pt-D4-Helmholtz`.

- Simulated steered ultrasound with smooth interfaces (`results/bench3.json`). At 8 points per wavelength, `9pt-D4-LW` took `1.1235754109999334` CPU s with `0.7038471700864285`° RMS phase error. At 40 points per wavelength, `5pt` took `292.456490571` CPU s with `1.9902585358135012`° RMS error.

The study uses synthetic two-dimensional scalar models. Dispersion results apply to a uniform medium. The photonic comparison covers the two simulated geometries, and the ultrasound results have no clinical validation.
