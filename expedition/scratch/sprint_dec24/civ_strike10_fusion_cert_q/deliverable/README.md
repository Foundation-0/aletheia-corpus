# FusionCert-Q

FusionCert-Q lets control engineers check when a tokamak model loses vertical control under a voltage limit. Six certificates cover wall contact, recovery and the effect of changing the controller. The checker uses integer and rational arithmetic throughout.

## What the limit changes

Start the plasma `1/25` m above centre with zero currents. The nominal linear quadratic regulator (LQR) initially requests a poloidal field (PF) coil drive of `-257213/25000` m/s. The supply can deliver only `-3/2` m/s. These are voltage values scaled into equivalent displacement per second.

| Controller | Certified outcome |
| --- | --- |
| Unlimited nominal LQR | Absolute displacement stays at or below `527/10000` m for all time. |
| Same LQR with clipping | First contact with the positive wall at `3/10` m occurs in `(927/1000, 117/125]` s. |
| Recovery controller with the same clipping limit | Every initial displacement up to `21/400` m in magnitude stays inside the wall. Baseline control resumes by `8` s. |

The last guarantee allows growth rates from `36/5` to `44/5` per second, vessel times from `3/25` to `9/50` s and a persistent disturbance of magnitude at most `3/400` m/s. The certified clearance is at least `1/200` m. With a persistent disturbance, recovery means staying inside a bounded set.

The model represents a vertical displacement event (VDE) by first wall contact. Its rigid plasma and lumped vessel and coil omit two-dimensional free-boundary magnetohydrodynamics (MHD), halo currents and post-contact loads. The parameters are illustrative. These results cannot set operating limits for a device.

## Reproduce the checks

Run the following in the directory containing this file. The checks use the Python standard library and were tested on CPython 3.14.8. Regeneration overwrites the six JSON files. The second checksum pass checks that regeneration preserved their bytes.

```sh
set -eu
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B check_fusion_certificate.py --all
python3 -I -B mutation_tests.py
python3 -I -B fusion_cert_engine.py
sha256sum -c SHA256SUMS
```

The checker should print six `ACCEPT` lines, `agreement PASS` and `ACCEPT`. A named file checks one certificate. Only the joint report establishes the comparisons across certificates. The generator proposes proofs and the checker imports no generator code.

For a diagnostic run, `--unbound` skips the trusted statement digests. The literal study definition, statement checksum and proof checks remain active. Success in this mode returns `5` so it cannot pass as a pinned run.

```sh
status=0
python3 -I -B check_fusion_certificate.py --all --unbound || status=$?
test "$status" -eq 5
```

| Exit | Meaning |
| --- | --- |
| 0 | Pinned acceptance |
| 1 | Mathematical rejection |
| 2 | Invalid certificate format or command line |
| 3 | Statement, checksum or file identity mismatch |
| 4 | Execution or file error |
| 5 | Diagnostic acceptance |

## Compare interpreter modes

These commands compare the complete reports byte for byte. Each report includes the statement and file digests, the verified claims and the joint verdict.

```sh
set -eu
export CUDA_VISIBLE_DEVICES=""
out=$(mktemp -d)
trap 'rm -f "$out/base" "$out/opt" "$out/strict" && rmdir "$out"' EXIT
python3 -I -B check_fusion_certificate.py --all --json > "$out/base"
python3 -I -O -B check_fusion_certificate.py --all --json > "$out/opt"
python3 -I -B -W error check_fusion_certificate.py --all --json > "$out/strict"
cmp "$out/base" "$out/opt"
cmp "$out/base" "$out/strict"
sha256sum "$out/base" "$out/opt" "$out/strict"
```

The expected SHA-256 for each JSON report is `b023aabbd3b8d9692c1266c20fe4ac36263765c0d51f43f19cb046f635b42e67`.

[Findings](FINDINGS.md) gives the displacement brackets and audit results. [Methods](METHODS.md) defines the model, control switches, rational bounds and proof obligations.
