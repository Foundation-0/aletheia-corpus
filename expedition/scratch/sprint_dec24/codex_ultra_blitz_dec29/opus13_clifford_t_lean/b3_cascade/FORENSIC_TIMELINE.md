# Forensic Timeline: math0#454 -> math0#498 -> math0#499

Date: 2026-12-30. Prepared under SOP-29 B3 Breakthrough Cascade. CPU-only, zero GPU, zero Lean builds performed during preparation of this document.

## Chain of Custody

### math0#454 (prior baseline, merged)

- Repository: `Foundation-0/math0`
- Role: prior baseline Clifford+T circuits (`u14/` and `door32/` directories)
- Referenced by #498 as the comparison baseline for delta reporting
- Public URL: https://github.com/Foundation-0/math0/pull/454

### math0#498 (Clifford+T Arithmetic Frontier, OPEN)

- PR: https://github.com/Foundation-0/math0/pull/498
- Branch: `feat/clifford-t-fixed-width-arithmetic-frontier`
- Commit: `62cd1a3ae10004af5fb1dab90e8a8c47a6707f7e` (141 files)
- Study directory: `studies/clifford-t-fixed-width-arithmetic-frontier/`
- Verifier: `verify_quantum_tcount.py` SHA-256 `29840e8ba9f39afcea3451831bd273b35c4a735916f50225f4753d0b790afa0f`
- Bundle: `lean_handoff_bundle.json` SHA-256 `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`

#### Verified schedules (639 across 19 benchmarks, 73 Pareto QASM circuits)

| Benchmark | Width | T / T-depth / CNOT | Delta vs prior |
|---|---|---|---|
| `qcla_adder_10` | 36 | 79 / 20 / 208 | -52 T vs GTO 131; -59 D, -24 C vs #454 79/79/232 |
| `qcla_com_7` | 24 | 67 / 16 / 120 | -24 T vs GTO 91; -33 D, -5 C vs #454 67/49/125 |
| `adder_8` | 24 | 79 / 27 / 146 | -74 vs GTO 153 |
| `qcla_mod_7` | ? | 187 / 55 / 470 | -17 vs GTO 204 |
| `ham15-low` | ? | 85 / 37 / 238 | -4 |
| `ham15-med` | ? | 180 / 82 / 362 | -13 |
| `mod_mult_55` | ? | 17 / 6 / 41 | -3 |
| `gf2^6_mult` | ? | 69 / 4 / 382 | new |
| `gf2^7_mult` | ? | 97 / 5 / 580 | new |
| `gf2^8_mult` | ? | 99 / 5 / 712 | -24 T vs Fisher 123; -16/-109/-93 vs #454 115/114/805 |
| `gf2^9_mult` | ? | 135 / 5 / 1055 | new |
| `gf2^10_mult` | ? | 139 / 5 / 1157 | -18 T vs Fisher 157 |

#### Honest FRONTIER_OPEN disclosures

- `mod_red_21`: 70 vs GTO 64 (missed frontier)
- `gf2^5_mult`: 59 vs Fisher 49 (V-branch transfer unverified)

#### Verification results (3x R4 exact parity)

- Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
- All RC=0, 0-byte stderr
- Byte-identical stdout SHA-256: `069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db`
- PASS line: `PASS 19 benchmarks 73 candidates 12 replays 102/102 rejected`
- Mutations: 102/102 rejected
- Fresh-clone: `sha256sum -c SHA256SUMS` 140/140 OK

#### apros gate results

- Staged `README.md`: PASS 0/0
- Staged PR body: PASS 0/0
- Live PR body (re-fetched): PASS 0/0

### math0#499 (Pure-Init Lean 4.37.1 Formalization, OPEN)

- PR: https://github.com/Foundation-0/math0/pull/499
- Branch: `feat/clifford-t-fixed-width-arithmetic-lean`
- Commit: `e15f901b4b0854b6278a8710b258288081872fee` (49 files)
- Study directory: `studies/clifford-t-fixed-width-arithmetic-lean/`
- Bundle SHA-256 (from #498): `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`
- Cross-references in PR body: `#498` and `#494`

#### Five proved theorems (literal gate-list unitary amplitude equivalences)

| Index | Lean name | n | Ref gates | Physical gates | (t, d, c, extra) |
|---:|---|---:|---:|---:|---|
| 0 | `u14_adder_exact` | 36 | 113 | 348 | (90, 25, 238, 0) |
| 1 | `u14_com_exact` | 24 | 95 | 312 | (67, 27, 203, 0) |
| 2 | `adder10_79_20_208_exact` | 36 | 113 | 307 | (79, 20, 208, 0) |
| 3 | `com7_67_16_120_exact` | 24 | 95 | 229 | (67, 16, 120, 0) |
| 4 | `gf4_39_4_138_exact` | 12 | 33 | 221 | (39, 4, 138, 0) |

Each theorem has the form:

```lean
wellFormed n ref ∧ physical n ops ∧
cost n ops = (t, d, c, 0) ∧ measurements ops = 0 ∧
(∀ x y : Nat, x < 2^n → y < 2^n → amp n ops x y = amp n ref x y)
```

Amplitude equality includes global phase. Zero extra ancillas. Zero measurements.

#### Proof engine: discrete-derivative mod-8 phase-polynomial certification

- `ANF.lean`: `check8_sound` proves phase equals `4Q` mod 8 via Boolean polynomial arithmetic
- Phase coefficients checked through discrete derivatives (one per path variable) instead of 29,317 / 20,876 / 1,351 subset evaluations
- `Matrix.lean`: matrix-product theorem and single-gate matrices
- `PathSum.lean`: `path_expand` by induction on gate list
- `Cyclotomic.lean`: `ℤ[ω]`, ring laws, `ω⁴ = -1`, `√2 = ω - ω³`
- `Checker.lean`: `eliminate`, `circuit_sound`, `certify_sound`, `amp_eq_of_realizes`
- Imports only `Init`. No Mathlib. No `sorry`. No added axioms. No `native_decide`.

#### Build and kernel-check timings

| Step | RC | Wall (s) | Jobs | Warnings |
|---|---:|---:|---:|---:|
| `lake build CliffordT` (clean, empty `.lake/`) | 0 | 39.85 | 73 | 0 |
| `lake env leanchecker --fresh CliffordT` | 0 | 129.63 | ? | 0 |
| `dev/Axioms.lean` | 0 | 0.83 | ? | 0 |
| `dev/Neg.lean` | 0 | 21.45 | ? | 0 |
| `dev/NegComparator.lean` | 0 | 20.40 | ? | 0 |

Fresh-clone verification: same results at commit `e15f901b4b0854b6278a8710b258288081872fee`.

#### Axiom audit (13/13 standard axioms only)

All 13 audited declarations depend only on: `propext`, `Classical.choice`, `Quot.sound`.

#### Negative controls (24/24 rejected)

- `dev/Neg.lean`: 17/17 rejected
- `dev/NegComparator.lean`: 7/7 rejected
- Categories: altered T sign, flipped mask bit, wrong target wire, wrong H count, cost off by one, missing residual term, global phase -1, reference missing ccz, outputs exchanged, invalid gates

#### Data integrity

- Literal checker stdout SHA-256: `fefc1cd5c8f19417d463068b455c1b3f4e43c003bd5281ddf2bad93d77cd0fb8` (13/13 checks, 3 Python modes byte-identical)
- Regeneration checker stdout SHA-256: `83cbcf33e06b7da86eb0d685997f47b0fcaf44c29936f923de63715995da3b8d` (27/27 files identical, 3 Python modes byte-identical)
- `sha256sum -c SHA256SUMS`: 48/48 OK (staging and fresh clone)

#### apros gate results

- Staged `README.md`: 0/0
- Staged `lean_receipt.txt`: 0/0
- Actual commit message: 0/0
- Staged PR body: 0/0
- Re-fetched live PR body: 0/0 (also passed --dupes --strict)

## Honest Scope Disclosures (Law 4)

1. **Fixed literal gate lists, not optimality proofs.** The five theorems in #499 cover specific gate lists. They say nothing about optimality, other widths, or general circuit families.
2. **FRONTIER_OPEN on `mod_red_21` and `gf2^5_mult`.** The #498 search did not close these two benchmarks; honest misses are disclosed in the README and PR body.
3. **T depth uses a specified clock rule** for the given gate order, not a minimum over reorderings.
4. **GTO (arXiv:2612.06602) and Fisher et al. (arXiv:2603.29894) are preprint comparisons.** Fisher scoring diagonal signatures at free Clifford completion.
5. **Reference lists are the bundle's.** Their upstream `.qc` files were not downloaded or compared with recorded pins.
6. **Hardware noise, routing and connectivity are not modelled.**
7. **CNOT trade-offs disclosed**: prior baseline uses fewer CNOTs on ham15-low, ham15-med, mod_mult_55, adder_8, selected qcla_mod_7.
8. **T-par lower QCLA T-depths 11 and 12** exist at higher T and CNOT under a different cost model.

## Key File SHA-256 Pins

| Artifact | SHA-256 |
|---|---|
| #498 verifier `verify_quantum_tcount.py` | `29840e8ba9f39afcea3451831bd273b35c4a735916f50225f4753d0b790afa0f` |
| #498/#499 shared bundle `lean_handoff_bundle.json` | `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84` |
| #498 R4 stdout (3x byte-identical) | `069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db` |
| #499 literal checker stdout | `fefc1cd5c8f19417d463068b455c1b3f4e43c003bd5281ddf2bad93d77cd0fb8` |
| #499 regeneration checker stdout | `83cbcf33e06b7da86eb0d685997f47b0fcaf44c29936f923de63715995da3b8d` |
| #499 `CliffordT/ANF.lean` (check8_sound) | `dd6219d7afe7d09198c26c77fa2b3a983cb84599d6cb64fc61e6c923788de64b` |
| #499 `CliffordT/Matrix.lean` | `4b15fdec4c1083f30f77be3f235ef4f65e980da0e6fe72c5d87164104a619460` |
| #499 `CliffordT/Checker.lean` | `485585eeab893201612eb80901a93221420724c0c3465c18ebd09b1ba0322d28` |
| #499 `CliffordT/Cyclotomic.lean` | `0c1700a710c3d22189f14d4b1e1597b6b600684f15fd7cb043c81d98d7e4a92b` |
| #499 `CliffordT/PathSum.lean` | `9ed3e4e9a3f8baf618d75e475973b25298dbe478f5e581a37c2b72c65d2e6d2b` |
| #499 `CliffordT/Semantics.lean` | `05c392b31fdfd93af38c0bbdd72f13f6f366a9dac845b6bff34628d8ea8f309a` |
