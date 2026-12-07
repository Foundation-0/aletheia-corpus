# Receipt: `EXP-P388-JACOBI-DFT-LEAN` (`p388-jacobi-lean`)

- **Worker:** `@p388-jacobi-lean` | **Date (UTC):** `2026-12-03` | **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `0` GPU launches, pure Python stdlib)
- **Study Path:** `$HOME/Projects/expedition/studies/p388_jacobi_dft_lean/`
- **Quarantine & Novelty:** Strict **clean-room** (`0` code/text copied from `license:null` Portal 388 `CassOnMars/rhoboat`, `0` Mathlib, `0` external Lean packages); `Law 4` novelty tier `N0`.

## 1. Pure-`Init` Lean 4.36.0 Certification (`90 / 90` Public Theorems)
- **`lake build` (`JacobiDoubling` + `VerifyAxioms`):** `PASS` (`7` jobs, `0` errors, `0` warnings).
- **`leanchecker --fresh`:** `JacobiDoubling` `RC=0` and `VerifyAxioms` `RC=0` (`.lake/` cleaned after verification).
- **Axiom Footprint (`VerifyAxioms.lean`, `90/90`):**
  - `6` theorems: `[]` (zero axioms)
  - `27` theorems: `[propext]`
  - `57` theorems: `[propext, Quot.sound]`
  - Forbidden axioms (`Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **`0`**
- **Scope Verified Universally over `Int`/`Nat`:**
  1. Classical Jacobi quartic $E_a : Y^2 = X^4 + 2a X^2 Z^2 + Z^4$ in extended coordinates `(X : Y : Z : XX : ZZ)`: `0M+8S` doubling `dbl0M8S` exact `scaleJ 4` equivalence to canonical `dblCanon`, curve-closure & `XX3 = X3^2, ZZ3 = Z3^2` invariant preservation (`dbl0M8S_extValid`), cleared-denominator affine equivalence (`dbl0M8S_affine_equiv`), identity `(0,1,1) -> (0,16,4) ~ (0,1,1)`, 2-torsion `(0,-1,1) -> (0,16,4) ~ (0,1,1)`, negation equivariance, projective homogeneity, unified `addCanon` laws, Lean R5 sign-mutation negative control (`dbl0M8S_sign_mutation_fails`), and birational Weierstrass cubic equivalence $W^2 = 2(S+a)(S^2-1)$.
  2. Weber-8 CM quadratic form $4n - t^2 = D v^2$: $n \equiv 1 \pmod{16}, D \equiv 7 \pmod 8 \implies 8 \mid v \land t \equiv 2 \pmod 4 \land (16 \mid M_- \lor 16 \mid M_+) \land 64 \mid M_- M_+$, mod-64 refinements (`16|v -> 64|M_±`, `v≡8 mod 16 -> v_2(M_±)=4`), R5 sharpness witness (`D≡3 mod 8`), and multi-base hazard bounds `(K-1)/(2K)`.
  3. Universal Vieta polynomial factorization (`polyFromRoots_vieta_full` for all root lists and indices), Newton power-sum identities (`p1, p2, p3`), shifted-root identities (`csc^2 = 1 + cot^2`), exact closed-form cotangent/cosecant binomial Vieta sums for all odd $n = 2m+1$ ($\sum \cot^2, \sum \csc^2, \sum \cot^4, \sum \csc^4$), universal odd Dirichlet character / generalized Bernoulli $B_{3,\chi}$ identities (`S_0=0`, `S_2=p*S_1`, `2 p^3 B_{3,chi} = 2(S_3 - p^2 S_1)`, `6 | (S_3 - p^2 S_1)` for $\gcd(p,6)=1$), and zero-axiom Legendre witnesses for `p ∈ {3, 7, 11, 19, 23}`.

## 2. Independent Pure-Python Oracle, `3x -I` Parity, & `audit-check`
- **Dual Operation-Count Audit (`dbl_0m8s_kernel`):** Both static Python `ast` walk AND dynamic `_TrackedVal` runtime tape certify **`M = 0`**, **`S = 8`**, **`D = 3`**, `forbidden_ops = 0`, and both detect the R5 `1M+7S` negative control (`E * Y`).
- **Exhaustive Finite-Field & Exact-`Q` Oracle:** `40` curves across `8` balanced primes (`17, 23, 29, 43, 61, 83, 101, 131`), `2392` affine points (`112` 4-torsion `Z'=0` edge cases), `9568` projective checks, `2312` birational checks, `5072` iterated 8-step doublings, `7` nonsingular exact-`Fraction` rational cases: **`0` mismatches**; `5/5` R5 single-fault kernel mutants detected.
- **Weber-8 Oracle:** `1676` solutions (`n <= 16385, D <= 127`) verified `100%` (`176` mod-64 `16|v`, `242` mod-64 `v≡8 mod 16`, `secp256k1 n mod 64 = 1`), plus `61` R5 `D≡3 (mod 8)` counterexamples.
- **Vieta & 40-Digit 3-Way Dirichlet $L(3, \chi_{-p})$ Oracle (`p ∈ {3, 7, 11, 19, 23}`):** Exact Vieta `cot^2/csc^2/csc^4` sums match 80-digit `Decimal` to `< 1e-50`; exact rational `R_3(p)` (`4/81`, `32/343`, `12/121`, `44/361`, `96/529`), independent Euler–Maclaurin Hurwitz series, and finite `cot*csc^2` sums agree to `< 1e-45` (**40-digit bit-identical** on `5/5` primes), with R5 `p=7` sign-flip detected (`|Delta| > 0.1`) and `403/403` short-Weierstrass Vieta collinearity checks passed.
- **Parity & Programmatic Report Gate:**
  - `verify_jacobi_dft.py --check-report REPORT.md`: `REPORT_PARITY_OK tokens=49 sha_hits=2`, `canonical_sha256=e2317860fb2e00b687853fe52e14bab7456f99ec8e8c040969276f9c00fd30ca`, `rss_mib=24.391`, `wall_s=0.1205`.
  - `env -u` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): strictly bit-identical `stdout` (`b63b30219d99819ece66865f373110ec5e5208974e70349860120ef8f4212fa5` full; `ce9976b7ba9bc74722bc363892b03ad49e6179b4bb5d748b7a3175d8d9b2827a` `--selftest`).
- **`audit-check`:** `audit-check studies/p388_jacobi_dft_lean --scripts verify_jacobi_dft.py --lean-audit --allow-project-import JacobiDoubling --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`8` files, `r4=1/1`, `2` Lean files, `0` findings, `0` notices).

## 3. Artifact SHA-256 Manifest (`studies/p388_jacobi_dft_lean/`)
| File | SHA-256 |
|---|---|
| `JacobiDoubling.lean` | `00982a6533f2740e39a013c136161e12797f79c9bc67d45808d798d5f00cc3dd` |
| `VerifyAxioms.lean` | `7a737629db71856bd313511428b72d84c811dfc29c4adc662837f2f24f1d132f` |
| `lakefile.toml` | `ddda055aa46a920c0b3bd0425cfd96fba246880e4a4959b261dc65909d9240ee` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_jacobi_dft.py` | `19706bb4ca725331c669def87c42b571cc9d50283d57d13c61f7dfc7bee61f2f` |
| `results.json` | `e15771dea8783b9fff1d74a08246a914e7c59dbc7c39d9ebea625551c7a91714` |
| `REPORT.md` | `0e9c15c3d2f0b1ef13196f1996ae5ebb933fa44a3b1c39bc13eb9587b6c82245` |
