# LPI-356 · Phi Keystone verification receipt

SHA-256 of complete files, including final newlines.

| Artifact | SHA-256 |
| --- | --- |
| `PhiKeystone.lean` | `ebf87cbc4baf061863c0a55a83e8c9a71f242ddd0e294518cb7dcb555e0c8200` |
| `PHI_KEYSTONE_LEAN_AUDIT.txt` | `0ecb3a4cf2ced2645e0e16ab5cd90b265138e78b46a56946ef97bcc9b7f897c8` |
| `verify_phi_keystone.py` | `57865eace92a385076b9dfc826f33bd12902a68c61c6ce117aa02bb2d13ed33e` |
| `test_phi_keystone_faults.py` | `47a7d0794ae6aa99a65c28001451b0e0defcf042d0350c5fcfa9df9e232ecd1b` |
| `PHI_KEYSTONE_CERTIFICATE.json` and verifier stdout | `d53f3c9e28cc12e8e79e488325546bf97d1aa00980fbcab022299ce68020ec38` |
| `PHI_KEYSTONE_EXPLORATION.md` | `2348bc15fbf9c6bc95a62abad0e12a422beed3bfa7d3059945c52323f27d939a` |

**Lean 4.36.0.** Clean `Init`-only build with `-DwarningAsError=true` reproduced the audit byte for byte with empty stderr. The audit covers 54 theorems and one ring instance. Of these, 21 are axiom-free. The dependency union is `propext`, `Classical.choice`, and `Quot.sound`. Zero `sorry`, `admit`, `axiom`, `implemented_by`, or `opaque` tokens. The optional `leanchecker --fresh` run timed out at 25 s.

**Python 3.14.8.** Both scripts exited 0 with empty stderr and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`. The fourth mode, `-I -O -B -W error`, matched both stdout hashes. Each source has zero `assert` statements and zero float literals. An instrumented verifier replay checked 18,206 exact divisions.

**Stdout SHA-256.** The verifier matched the certificate file above byte for byte. The fault harness emitted `65810be449638807810a30ac50c5d7efb90506546b0abf57e4ceecd1219390bb`. Canonical `results` SHA-256 is `d04e1286587f16331080fbbf4b6cf5b7cd01c28f0daa9dd354fbd729fb5dc0ca`.

- **F1 · π → φ.** Transcendence precludes nontrivial finite carries in base π. In ℤ[φ], division by φ sends `(a,b)` to `(b−a,a)`. The prime 2 is inert and the sharp approximation constant is a liminf.
- **F2 · Metallic controls.** The carry `2 = φ + φ⁻²`, the Q5 threshold, and exactness in the cyclic 12-point shape family select φ. Silver and bronze share unit inversion and the companion period law. Silver beats gold on both spacing metrics at 12 samples.
- **F3 · Width.** `F_(L+2)` legal words give a width factor between `1.44042` and `1.44043`, about **44.04%** more raw positions than unrestricted binary. Legal words `000` and `010` witness a one-bit collision under the legality check.
- **F4 · Sampling.** The 120-quaternion `2I` is an exact degree-11 design on S³, minimal under equal-weight deletion. All 60 antipodal pairs are essential at degree 11. Its 24-quaternion `2T` subset has exact degree 5.
- **F5 · Base controls.** `3/2` and the Salem unit fail finite representation of 2. Plastic gives `100.00001`, with periods 14 and 28 for `1/4` and `3/4`. Binary gives `10`.
- **F6 · Lost information.** Queue magnitudes lose sign, boundary admittance loses interior topology, and scalar spectra lose rotation order. The golden period grows from 3 mod 2 to 6 mod 4. In the two metallic suborder examples the ambient periods of 1 and 4 become 2 and 20.
- **F7 · Fields.** The Schur row takes a factor of 30 to clear into ℤ[φ]. The V120 trace lies in ℚ(φ) and is nonintegral, with norm `−11/4`. V720 requires adjoining √2.
- **F8 · Evidence.** All 15 injected faults failed at their intended checks in each mode. The exploration’s F1–F8 evidence agrees with the exact certificate, the Lean algebra audit, and the accompanying analytic arguments.
