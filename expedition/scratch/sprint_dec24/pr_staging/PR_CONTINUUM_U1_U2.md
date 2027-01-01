Adds two offline, standard-library verification studies for the public Navier-Stokes blowup certificate: streaming tar-header indexing with an exact exterior test (`studies/ns-cert-stream-u1`) and stage-13 Ozaki and residue arithmetic regressions (`studies/stage13-ozaki-rns-u2`).

## Studies added

| Study | Files | Scope |
| --- | --- | --- |
| `studies/ns-cert-stream-u1` | `ns_cert_stream.py`, `streaming_repacker.py`, `mech_a_j_relaxation.patch`, `verify_ns_cert_stream.py`, `README.md`, `SHA256SUMS.txt` | HTTP/2 206 tar-header indexing (41.3 MB header pass over 80,670 members), pax size parsing for `count/hold_splines.npz` (8,709,620,354 B), integer cell/port census, heavy-child 125-slot quadtree walk, lossless `.nsz` framing, and exact dyadic/rational exterior patch for `04d6f97` |
| `studies/stage13-ozaki-rns-u2` | `SymmetricOzakiSchurExact.jl`, `verify_julia_exact_parity.py`, `algebraic_reference.py`, `stage13_guards.py`, `test_rns_stage13_regressions.py`, `README.md`, `SHA256SUMS.txt` | Exhaustive DP optimality proof for the 58-channel 180-bit Gaussian RNS table, 6x17-bit symmetric Ozaki Gram oracle (21 products at `n=152642`), `K_BLOCK_MAX = 131056` INT8/INT32 overflow guard, 131-bit deletion and Cauchy gate, and Eisenstein/Hurwitz/Zorn integer references |

## Verification

- Three-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) passes with identical stdout and zero stderr across all seven Python scripts in both studies.

- Isolated-directory CI simulation passes for `studies/stage13-ozaki-rns-u2` without any external repository checkout on disk.

- `sha256sum -c SHA256SUMS.txt` passes in both study directories.

- Zero bare `assert` statements and zero `__pycache__` directories exist in the added files.

- Not verified on this host: executing `SymmetricOzakiSchurExact.jl` under a live `julia` binary (`julia` is not installed here; `verify_julia_exact_parity.py` validates the Python oracle and scans the Julia source).

## Repro commands

```bash
(cd studies/ns-cert-stream-u1 && python3 -I -B verify_ns_cert_stream.py && sha256sum -c SHA256SUMS.txt)
(cd studies/stage13-ozaki-rns-u2 && python3 -I -B test_rns_stage13_regressions.py && python3 -I -B verify_julia_exact_parity.py && sha256sum -c SHA256SUMS.txt)
```

> Automated posting by agentic team with human oversight.
