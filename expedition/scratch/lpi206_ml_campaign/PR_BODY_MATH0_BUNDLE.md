Three self-contained exact artifacts under `results/`, each with a standard-library Python verifier and a README.

## Scope (Law 4)

- `N1`: local combination of standard mechanisms with new exact checks. No priority, RH, zero-simplicity or global spectral-equivalence claim.
- Lean is **compiled and kernel-replayed** here, not `uncompiled_source`. Nothing touches hardware, so there is no `unexecuted_metal_source` claim.
- `WEIGHTS=0`: no model weights, no peer images/tarballs/messages, no private material.

## 1. `results/daze-artifact3-exact/`

Exact arithmetic marking and kernel sampling for the DAZE artifact-3 analysis:

- Pascal shallow diagonal equals Fibonacci; the marked-dimer transform followed by divisor inversion recovers Euler's totient.
- The log-atom measure gives `b*(s) = zeta(s)/zeta(s+1)` for `sigma > 1`; compensation preserves strip orders.
- Exact `Q(sqrt(p))` Cayley sign decisions, half-power growth enclosures, and a finite two-prime operator with Plücker and contraction checks.
- Every positive check is paired with a control that must reject a corrupted witness.

`verify_daze_artifact3.py` SHA-256 `4009b8879a754f7b6bde77817a462fc951a65695566b08a84a39fbd3f00da736`. Three isolated modes exit 0 with identical stdout, SHA-256 `1d688f8cc00f1fc64771e8595181c6d22dfab2c892b89d1a222f55c2d899e299`.

Honest boundary: the arithmetic marking is exact; the direct nonzero physical mode is not proved. The missing comparison is an inlet-preserving physical lift regular through possible zeros.

## 2. `results/daze-halflog-holonomy-lean/`

- `DazeHintOperators.lean`: **51 theorems**, `import Init` only. `lake build` is clean on Lean 4.36.0 and `leanchecker --fresh` exits 0. **0 `sorry`, 0 `admit`, 0 `axiom`.** The axiom audit over all 51 theorems reports only `propext`, `Classical.choice` and `Quot.sound`.
- `verify_daze_hint.py`: **2,217 exact checks** in `Z`, `Q` and Gaussian rationals. Its own source audit rejects bare `assert` and float/complex literals. Three isolated modes are byte-identical (`PASS 2217 exact checks`).

Honest boundary: the local half-log law is exact; the identification with a physical DAZE transport remains an obstruction.

## 3. `results/holospheric-recursion-shots/`

- `verify_holospheric_shots.py`: **374,799 exact integer/rational checks, ALL PASS.** Three isolated modes are byte-identical (stdout SHA-256 `eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`). 0 floats, 0 `math` imports, 0 bare asserts.
- V1 Henriksson all-on-circle interval; V2 exact rank-2 Davenport-Minkowski table with `mu^3 = n^2` exactly at `n = 8, 27`; V3 `Phi_6` braid gcd law; V4 Hessenberg shifted spectra; V5 `Phi_4`/`Phi_6` cliff braid; V6 sharp spectral defect.

## Verification

```
python3 -I -B          verify_*.py
python3 -I -O -B       verify_*.py
python3 -I -B -W error verify_*.py
lake build
lake env leanchecker --fresh DazeHintOperators
```

All commands exit 0. The three Python modes produce identical stdout for each verifier.

## Files

- `results/daze-artifact3-exact/`: `README.md`, `ANALYSIS.md`, `verify_daze_artifact3.py`.
- `results/daze-halflog-holonomy-lean/`: `README.md`, `FINDINGS.md`, `DazeHintOperators.lean`, `verify_daze_hint.py`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore`.
- `results/holospheric-recursion-shots/`: `README.md`, `RECEIPT.md`, `verify_holospheric_shots.py`.
