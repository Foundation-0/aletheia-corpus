# SMRCert-Q

SMRCert-Q checks how long a model of a small modular reactor can remove decay heat during a station blackout. Engineers can replay four proofs with integer and rational arithmetic. The results apply to the stated equations and assumptions. They cannot establish safety for a plant.

## Reproduce the checks

Run these commands from this directory on Linux with Python 3.14 and the standard library. The scripts use eight workers and the fork start method.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_smr_certs.py
python3 -I -B verify_smr_certs.py --unpinned
python3 -I -B mutation_tests.py
```

Both runs accept 4/4 certificates. The independent verifier checks 148621 slope bounds and 219896 safety inequalities. Pinned mode compares body digests with stored values. Unpinned mode still checks canonical JSON, embedded digests, model parameters and every proof. The tests detect 300/300 mutations in each mode.

## Check reproducibility

The following loop rebuilds the certificates outside the sealed directory. It compares every certificate and each command's output across ordinary, optimised and warnings-as-errors runs.

```sh
set -e
work=$(mktemp -d)
for mode in std opt warn; do
  case "$mode" in
    std) set -- -I -B ;;
    opt) set -- -I -O -B ;;
    warn) set -- -I -B -W error ;;
  esac
  python3 "$@" smr_engine.py --out "$work/$mode" > "$work/build.$mode"
  diff -r certs "$work/$mode"
  python3 "$@" verify_smr_certs.py > "$work/pinned.$mode"
  python3 "$@" verify_smr_certs.py --unpinned > "$work/unpinned.$mode"
  python3 "$@" mutation_tests.py > "$work/tests.$mode"
  for log in build pinned unpinned tests; do cmp "$work/$log.std" "$work/$log.$mode"; done
done
```

[FINDINGS.md](FINDINGS.md) gives the time bounds and limits. [METHODS.md](METHODS.md) explains the proof and how the tests detect faults in the verifier.
