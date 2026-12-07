<!-- SPDX-License-Identifier: MIT -->
# Attribution and Licensing

## License coverage

All files in this bundle are released under the MIT License (see `LICENSE`).

| File type | SPDX header |
| :--- | :--- |
| `*.lean` (`Strike3.lean`, `VerifyAxioms.lean`, `Strike3/*.lean`) | `-- SPDX-License-Identifier: MIT` on line 1 |
| `*.py` (`verify_strike3.py`, `test_strike3_r5.py`) | `# SPDX-License-Identifier: MIT` on line 2 (after the shebang) or line 1 |
| `*.toml` (`lakefile.toml`) | `# SPDX-License-Identifier: MIT` on line 1 |
| `*.md` (`ATTRIBUTION.md`, `STRIKE3_RECEIPT.md`) | `<!-- SPDX-License-Identifier: MIT -->` on line 1 |
| `lake-manifest.json`, `lean-toolchain` | no comment syntax; covered by `LICENSE` |

`verify_strike3.py` enforces the SPDX headers on every `.lean`, `.py`, `.toml` and `.md` file.

## Third-party code

No third-party code has been copied into this bundle. The Lean library imports only Lean 4
core (`Init`); `lake-manifest.json` declares no packages (no Mathlib, no other dependencies).
The Python scripts use only the Python standard library.

## Mathematical references

The following published works provide mathematical context. They are cited for ideas and
background only; no text or code was taken from them.

- S. S. Gubser, J. Knaute, S. Parikh, A. Samberg, P. Witaszczyk, *p-adic AdS/CFT*,
  Communications in Mathematical Physics 352 (2017) 1019-1059, arXiv:1605.01061.
- S. V. Kozyrev, *Wavelet theory as p-adic spectral analysis*, Izvestiya: Mathematics 66(2)
  (2002) 367-376.
- A. Bendikov, A. Grigor'yan, C. Pittet, W. Woess, *Isotropic Markov semigroups on ultrametric
  spaces*, Russian Mathematical Surveys 69(4) (2014) 589-680.
- V. E. Zakharov, *Stability of periodic waves of finite amplitude on the surface of a deep
  fluid*, Journal of Applied Mechanics and Technical Physics 9(2) (1968) 190-194.
- W. Craig, C. Sulem, *Numerical simulation of gravity waves*, Journal of Computational Physics
  108(1) (1993) 73-83.
- S. N. Bernstein, *Démonstration du théorème de Weierstrass fondée sur le calcul des
  probabilités*, Communications de la Société Mathématique de Kharkov 13 (1912) 1-2.
- S. Amari, H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs 191, American Mathematical Society and Oxford University Press (2000).
- Y. Nesterov, A. Nemirovskii, *Interior-Point Polynomial Algorithms in Convex Programming*,
  SIAM Studies in Applied Mathematics 13, SIAM (1994).
