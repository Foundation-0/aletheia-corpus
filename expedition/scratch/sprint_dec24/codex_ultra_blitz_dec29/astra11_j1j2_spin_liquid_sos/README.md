# ASTRA-11 · Square-lattice spin-1/2 energy certificates

Start with [the report](ASTRA11_J1J2_SPIN_LIQUID_REPORT.md) for the results, the transfer argument covering odd and even sides, the exact arithmetic error budget and the translation identities. The data card is [here](certificate/README.md).

## Offline verification

Use a little-endian Linux machine with Python 3.11 or later. The full checker uses four worker processes and only the standard library. Only the search programs use compiled helpers, NumPy or SciPy.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4
sha256sum -c SHA256SUMS
(cd certificate && sha256sum -c CERTIFICATE_SHA256SUMS)
python3 -I -B verify_j1j2_exact.py
python3 -I -B verify_handoff.py
python3 -I -B -W error test_exact.py
python3 -I -B -W error check_lifts.py
python3 -I -B -W error check_reduction.py
python3 -I -B -W error mutations.py
```

The full checker also accepts a separate directory as its first argument. For the mutation suite, put the 325 binary files in `certificate/`. The public data manifest includes `meta.json`. If working from the small source bundle alone, the handoff and arithmetic microtests run without those binaries. The [handoff notes](HANDOFF.md) explain all scales, the pure-integer identity and the operator argument for that example.

`python3 -I -B run_r4.py` reruns both checkers under all three flag combinations and checks equality of stdout and absence of stderr. It rewrites the files in `r4/`. The shipped timings and digests are in `R4.txt`. `MUTATIONS.txt` lists each test and its rejection reason.

## Storage

The 281,025,984 bytes of binary factors belong in the dataset alongside `meta.json` and `CERTIFICATE_SHA256SUMS`. The source side ignores the binary files. No remote publication is needed for verification. The [search notes](search/README.md) explain how the candidates were found.

## Explore the envelope

Open [envelope.html](envelope.html) locally to read off exact lower bounds in steps of 1/10,000 throughout the interval from 2/5 to 3/5. The graph is a display companion. Its integer interpolation was checked against the metadata at all 2,001 positions. The proof covers the continuous interval.
