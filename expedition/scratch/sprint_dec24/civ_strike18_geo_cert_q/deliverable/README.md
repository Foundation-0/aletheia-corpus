# GeoCert-Q

GeoCert-Q lets researchers check how injection and cooling affect fault stress and electricity output in a model geothermal well pair. It proves bounds between time samples over 3,650 days, using integers and fractions.

## Run the checks

Use Python 3.11 or newer on Linux with the standard library and process forking. Run these commands in this directory.

```sh
python3 -I -B verify_geo_certs.py
python3 -I -B run_all.py
sha256sum -c SHA256SUMS
```

The first command checks all four proofs against their embedded hashes and the expected hashes in the verifier. The release check also rebuilds the certificates in empty directories, compares every byte and runs the fault tests. It repeats the checks with optimisation and with warnings treated as errors.

For a separate replay, run `python3 -I -B mutation_tests.py --replay`. This passes each altered body through the JSON reader. The default suite signs the edited objects in memory and tests the reader separately on damaged files.

`python3 -I -B geo_engine.py` replaces the four files in `certs/`. The engine reads proposed multipliers from `dual_hints.json`. The verifier reads neither the engine nor the hints. With `--unpinned` it still checks each embedded hash and all the mathematics. A local checksum detects changes only if you trust the reference copy.

## What the proofs cover

1. A pressure check misses slip because cooling reduces the stress holding a fault shut.
2. Small changes in friction, injection rate or permeability separate safe operation from slip.

3. Two fixed schedules draw down the producer. Both raise ten-year net electricity across the uncertainty box. Only the schedule labelled `balanced` requires reservoir pressure to stay at or below hydrostatic pressure.
4. Heat storage, water balance and fault stress limit what any admissible schedule can deliver. The bound also applies to feedback controls.

[FINDINGS.md](FINDINGS.md) gives the numbers. [METHODS.md](METHODS.md) defines the model, controls, calculations and proof limits.

The plant is a constructed example. It has one fault, fixed conductances outside the cooled zones and a fixed heat conversion efficiency. Output deducts pumping. It excludes outages, other plant loads and life cycle emissions. These checks cannot establish site safety, predict earthquake magnitude or authorise injection.
