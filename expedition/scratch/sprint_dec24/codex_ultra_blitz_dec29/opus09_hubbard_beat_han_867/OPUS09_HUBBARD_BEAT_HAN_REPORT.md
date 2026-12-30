# OPUS-09: exact lower bound for the doped 2D Hubbard model on the infinite square lattice

**Result.** For `H = -t Σ_<ij>,s (c†_is c_js + h.c.) + U Σ_i n_i↑ n_i↓` with `t = 1`, `U = 8`, density `n = 7/8`, every translation-invariant state on ℤ² has energy per site

```
e  ≥  -4178090731359259806605745 / 4835703278458516698824704  =  -0.864008912616969980…        (denominator 2^82)
```

Lean and the independent Python verifier prove this same fraction.

| bound on `e(U=8, n=7/8)` | value | status |
|---|---|---|
| **this work** | **-0.8640089126…** | exact rational, Lean kernel + independent Python |
| Han 2020, `K = 7` (arXiv:2006.06002, Table 2) | -0.867 | infinite lattice, numerical SDP; this work is higher by 0.002991087383 |
| `physics0#31` | -5521/6250 = -0.88336 | exact rational; this work is higher by 0.019351087383 |

Han's value and Hamiltonian convention were checked against the paper. Han's `K = ∞` entry, -0.77(3), is an extrapolation and not a bound.

## 1. Changed in this session: the Lean bound was weaker than the headline

The Lean sources as found stated `-4178091275520923633498761/2^82 = -0.864009025…`, which is 1.1e-7 below the Python value. The proof charged every rounding residual with the uniform bound `8·2^7`, while the Python verifier uses `2^p` for an operator with `p` pairs.

* `State.wb_abs`, `Bound.cv_bound`, `Bound.rest_le`, `Bound.final_sound`, and the checker functions `cw`, `tailAbs`, `final` now use the length-dependent bound `8·2^p`.
* The certificate data did not change: regenerating `Hubbard/Data/*` from `cert_main80.json.gz` gives byte-identical files.
* The Lean value now equals the Python value exactly, so there is no numerical gap.
* `Hubbard.lean` had never been compiled and did not elaborate. Its composition steps now carry explicit types.

## 2. Lean 4.37.1 (only `import Init`)

| theorem (namespace `Hubbard`) | statement, for every CAR algebra, translation-invariant state `S` and density 7/8 |
|---|---|
| `energy_exact` | `EnergyBound 4178090731359259806605745 4835703278458516698824704` |
| `energy_ge_exact` | `-4178090731359259806605745 ≤ 4835703278458516698824704 * S.w M.ham` |
| `energy_ge_decimal` | `-864008912617 ≤ 1000000000000 * S.w M.ham` |
| `energy_ge` | `-86401 ≤ 100000 * S.w M.ham` |
| `energy_gt_han` | `-867 < 1000 * S.w M.ham` |
| `Cert.run_sound` | an accepted certificate implies its bound, whatever the data are |

* `#print axioms`, all six: `propext, Classical.choice, Quot.sound`. No `sorryAx`, `Lean.ofReduceBool` or `native_decide`.
* The certificate is evaluated by the kernel (`decide +kernel`) in 16 pair segments, one Ward segment, one symmetry segment and the final comparison. `energy_exact` joins them, and the end state of each segment is the start state of the next.

| step (cap 8 GiB, no swap, shared Lean lock) | exit code | wall | largest process | whole job, peak |
|---|---|---|---|---|
| `lake build Hubbard`, from an empty build directory (101 jobs) | 0 | 57.3s | 1845 MiB | 3319 MiB |
| `leanchecker --fresh Hubbard` | 0 | 166.0s | 1628 MiB | 1196 MiB |
| negative controls, `dev/Neg.lean` | 0 | 17.0s | 3104 MiB | 2885 MiB |

Negative controls: the kernel evaluates six corrupted statements to `false`. They include the claim improved by one unit of the numerator, a segment with the wrong start or end state, and the Ward identities left out. Full output is in `lean_receipt.txt`.

## 3. Independent Python verifier

`verify_hubbard_doped_beat_han.py` uses the standard library with integers and `Fraction` only. It has no `assert`, no float literal and no use of `float`, and failures raise `RuntimeError` and exit with code 1.

* It re-derives 51840 operator products and 909 Ward identities from the anticommutation relations.
* 3× R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): exit code 0, 0 bytes of stderr, identical stdout with SHA-256 `2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654`.
* **63/63** mutations rejected. The Seed-12 case had been a no-op, because its pair `(-3,-1)→(-3,-1)` is its own reversal. The suite now reverses the first seed whose pair is not symmetric (seed 15), and that is rejected.
* Four bad input files (one factor entry off by one unit, a float, a wrong density, a missing file) are rejected with exit code 1.
* The bound lies below two rigorous upper bounds from small clusters, -0.4556 and -0.5508.

## 4. Scope (Law 4)

**Lean proves more than the brief assumed.** The brief left the fermionic reduction to Python. In fact Lean proves the whole implication from the anticommutation relations: the product rule, the Pauli (Ward) identities, D4 averaging, translation invariance, positivity of the averaged form, the norm bounds `|w(E(D))| ≤ 2^p`, and the identification of the Hamiltonian per site. The Python verifier is a second check of the same certificate.

**Not proved in Lean:**

1. That the thermodynamic-limit ground-state energy per site at density 7/8 is the infimum over translation-invariant states of that density. This is the standard averaging argument.
2. That such an algebra and state exist. The theorems are universally quantified, and existence is textbook material.
3. Independence from the Lean kernel. `leanchecker` replays every declaration with Lean's own kernel, including its big-number arithmetic; it is not a second implementation.

**"World record" is not established.** A short literature search found no better published bound for this case, but it was not exhaustive. No comparison was made with Anderson-type bounds from exact diagonalisation of larger clusters. The supported wording is "improves on Han's `K = 7` bound, with an exact, machine-checked certificate".

The gain over Han is 0.003 per site. Numerical estimates of the true energy are near -0.75 (Han's table quotes DMET -0.749(7)), so the bound is still about 0.11 below it.

## 5. Manifest for `Foundation-0/physics0`

Ready to package; nothing has been committed or pushed. `sha256sum -c SHA256SUMS` checks 55 files.

| path | content | sha256 (first 16) |
|---|---|---|
| `cert_main80.json.gz` | exact certificate | `aa97271409177c22` |
| `verify_hubbard_doped_beat_han.py` | independent verifier | `b8651f9489799001` |
| `lean/lakefile.toml` | build file | `57d424015d6a8e40` |
| `lean/lean-toolchain` | toolchain pin | `8fb7c58358b1b6d4` |
| `lean/Hubbard.lean` | headline theorems | `c2c9db1bfbcf1c9b` |
| `lean_receipt.txt` | build, axioms, replay and negative controls | `ccdf165f17100623` |
| `R4.txt` | parity receipt with full output | `123f1b77aff92f2c` |
| `lean/Hubbard/**/*.lean` | 48 modules: proofs, generated data, kernel segments | see `SHA256SUMS` |

Reproduce:

```
python3 -I -B verify_hubbard_doped_beat_han.py          # about 55 s
cd lean && lake build Hubbard                           # about 1 min, 4 GiB
lake env leanchecker --fresh Hubbard                    # 166.0s
```

Optional: `search/mklean.py` and `lean/dev/mkrun.py` generate `Hubbard/Data/*`, `Hubbard/Run/*` and `Hubbard.lean` from the certificate. They are not trusted; the kernel checks their output. `lean/dev/Neg.lean` holds the negative controls.
