# DesalCert-Q

DesalCert-Q checks water recovery, membrane limits and pump energy for an eight-element seawater reverse osmosis vessel. The four JSON certificates let an engineer replay the bounds with Python’s standard library. Run the commands in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_desal_certs.py
python3 -I -B verify_desal_certs.py --unpinned
python3 -I -B mutation_tests.py
```

The verifier reads no generator code. By default it checks each embedded SHA-256 digest, the release pins, the mathematical proofs and the full file manifest. Passing individual JSON paths checks just those certificates. The independent proof check with `--unpinned` still checks each embedded digest. It skips release pins and the manifest.

The embedded digest covers compact ASCII JSON with sorted keys and the top-level `sha256` field removed. The manifest hashes the actual file bytes. Pins identify the release relative to this verifier. Neither check authenticates the distributor.

## Reading the results

- [Findings](FINDINGS.md) gives the operating points, savings and limitations.
- [Proof](PROOF.md) derives the equations, interval comparisons, existence argument and energy floor.

- `cert1` compares two simplified calculations with the coupled vessel.
- `cert2` brackets the change in safety verdict on four disturbance paths.
- `cert3` checks the uniform and staged vessels on the same 649 cells.
- `cert4` bounds energy for all allowed grades and intermediate lifts at two feeds.

Cell quantities are integer multiples of 1/16777216. Rational strings are reduced fractions or integers. Input triples give salt in g/L, temperature in °C and mixing fraction. A tree node holds a zero-based axis and its two midpoint children. Each integer leaf indexes the corresponding record. Element numbers in violations start at one.

## Reproduction

```sh
out=$(mktemp -d)
python3 -I -B desal_engine.py "$out"
diff -qr certs "$out"
```

Without a directory the generator writes to `certs/`. For parity, repeat the scripts with `python3 -I -O -B` and `python3 -I -B -W error`. Compare certificate bytes and each script’s output.

The mutation suite tests 292 distinct corruptions in both modes. It recomputes digests for semantic changes and requires the expected rejection reason each time. Controls include a wider valid bound that passes proof replay while changing the release digest.
