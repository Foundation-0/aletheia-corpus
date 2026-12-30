# Doped square-lattice Hubbard model (U = 8, n = 7/8): an exact sum-of-squares lower bound

**OPUS-7 · 29 December 2026 · extends Door 80 and Strike 3**

## 1. Result

**e(U=8, n=7/8) ≥ −5521/6250 = −0.88336** per site, in units of t, for the infinite square lattice.

| Comparison | Value | This bound minus value |
|---|---:|---:|
| Previous certified bound (Door 80) | −1.0724884625 | **+0.1891284625** |
| Strike 3 at this filling | −1.14634125 | +0.262981 |
| Nonuniform 3×3 cluster SOS, floating point (Door 80 source table) | −0.966536 | +0.083176 |
| Han bootstrap, K = 7, floating-point SDP | −0.867 | −0.016360 |
| 8-site twisted-torus ceiling (Door 80) | −0.84950807 | −0.033852 |
| Mission target | −0.80 | not reached |
| AFQMC / DMRG estimates (not bounds) | −0.766(1) / −0.759(4) | below both, as required |

**The mission goal of passing −0.8495 was not met.** The bound improves the best previously *certified* value by 0.1891284625
and stops 0.0339 short of −0.8495. It is also weaker than Han's floating-point value.

### Correction to the brief

The brief treats −0.8495 as a proven baseline. It is not one. In Door 80 it is an **obstruction**: the largest value that local proofs
on the old five- and six-site supports could ever reach. The certified Door 80 bound was −1.0724884625. A proof above −0.8495 would
also be stronger than the best published numerical lower bound I know of at this point (Han, −0.867).

The brief's explanation of the stall (odd electron number, stripe mismatch) was not tested here, and nothing below depends on it.

## 2. Method

Let ω be a fixed-density ground state on an L×L torus, averaged over translations, the eight point-group maps, SU(2) spin rotations
and complex conjugation. L is larger than every support used. For all local operators:

* ω(O†O) ≥ 0;
* ω([H,X]) = 0, because ω is a mixture of energy eigenstates;
* ω([S⁺,X]) = 0, by spin symmetry;
* |ω(c†_A c_B)| ≤ 1.

The certificate writes the energy density as

h = E₁ + Σ_k D_k (L_k·O)†(L_k·O) + Σ_j x_j [G_j, X_j] + μ(n_↑ − n/2) + R,

modulo symmetry, so **e(n) ≥ E₁ − Σ|R_a|**. The rounding error is therefore charged in full and never ignored. The bound holds on every large
torus, hence in the infinite-volume limit. There is no patch embedding into an 8-site torus, so the Door 80 ceiling does not limit this method.

**Operators used** (one electron removed, and their adjoints):

* c_r within distance √5 of the origin;
* c†c c strings on up to two sites, plus three-site strings that contain the origin, within distance 2;
* all five- and seven-letter operators on each nearest-neighbour bond within distance 2;
* a small particle–hole set on the five-site star.

### What helped (floating-point optima)

| Operator set | Optimum |
|---|---:|
| Three-letter strings on the five-site star | −0.9918 |
| Same, with longer-range particle–hole and pair operators | −0.9623 |
| Three-letter strings on bonds within distance 2 | −0.9362 |
| … plus five- and seven-letter bond operators | −0.9195 |
| Two-site three-letter strings with range 2 | −0.9026 |
| … plus five- and seven-letter bond operators | −0.8885 |
| … plus three-site three-letter strings containing the origin | **−0.8834 (certified as −0.88336)** |
| *For Lean:* on-site and nearest-neighbour strings through the origin, blocks ≤ 15 | −0.98351 |

* Pair and long-range particle–hole operators together added at most 0.001 once strings of range 2 were present. Three-electron (T1) operators added
  0.0003 on the star set, the only place they were tried.
* Admitting all equations of motion for two-body operators, with extra free moments, changed nothing (tested on the star set, 9 digits).
* Lengthening the one-electron operators from √5 to √18 raised the small Lean set from −0.98351 to −0.96745, but going from √5 to √10 on a richer
  set gained only 0.004.
* Larger sets (full three-site strings, distance √5, five-letter strings on three sites) were started and stopped: they were too slow for this session.
  These are the natural next step.

## 3. Verification

| Check | Result |
|---|---|
| Exact value computed by the checker | −0.883358888161664 (claim: −0.88336) |
| Three interpreter modes | PASS, byte-identical output, empty stderr |
| stdout SHA-256, all modes | `4cfa4d5553108ea7714fcff56746ce249d02128d933706f8f2622056fbb13e5e` |
| Assert statements / float literals or `float()` calls in the checker | 0 / 0 |
| Main certificate | 30 blocks (largest 138), 1125 strictly positive pivots, 1499 operators, 19921 moment classes, 4257 linear identities |
| Smallest pivot / total rounding charge | 0.000000001474551163 / 0.000000156108 |
| Mutations of the small certificate | 40 of 40 rejected |

* Every factor has strictly positive diagonal and pivots, so positivity holds by construction. The checker recomputes all fermion algebra itself and shares no code with the search.
* The product, adjoint and commutator rules are compared with explicit operators on all 256 states of a 2×2 plaquette.
* Mutation tests run on the small certificate only. The large one was not mutated.

### Sanity against exact small clusters (floating point)

| Cluster | E/N | Bound below it? |
|---|---:|:--|
| 8-site torus, N = 7, periodic | −0.606907 | yes |
| 8-site torus, N = 7, best twist (Door 80) | −0.849508 | yes |
| 10-site torus, periodic, chord of N = 8 and N = 9 at n = 7/8 | −0.695517 | yes |

These are plausibility checks. The supports do not embed in tori this small, so the theorem makes no claim about them. No 12- or 16-site
diagonalization was completed: a 4×4 run was started and stopped to free memory.

The same relaxation, with a medium operator set, also stays below independently known energies elsewhere (`sanity.txt`, floating point):

| U | n | Relaxation | Reference |
|---:|---:|---:|---:|
| 0 | 7/8 | −1.69684 | −1.607770 (exact free band) |
| 0 | 1 | −1.70964 | −1.621139 (exact free band) |
| 4 | 7/8 | −1.17200 | −1.026 (AFQMC) |
| 8 | 1 | −0.61911 | −0.5247 (AFQMC) |

The half-filled value −0.61911 is higher than Strike 3's certified −0.64634125. It was **not** rounded or certified here.

## 4. Lean

`HubbardDopedLowerBound.lean` imports only `Init` and has 32 theorems.

| Check | Result |
|---|---|
| Imports | `Init` |
| `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` | none |
| `lake build` (Lean 4.37.1, under the shared lock) | rc = 0 |
| `leanchecker --fresh HubbardDopedLowerBound` | **rc = 0** |
| Axioms reported | propext, Classical.choice, Quot.sound |

**What Lean does and does not prove**

* Proved for any ordered commutative ring, so also for the reals: a certificate that passes the integer test bounds the energy of every feasible moment vector (`cert_sound`).
  `Block.q` is literally L D Lᵀ with positive pivots. `torus_split` and `limit_lower` cover the per-site sum and the infinite-volume limit.
* Kernel-evaluated on real data: the **small** certificate, giving −0.98352 (`star_relaxation_bound`, `thermodynamic_bound`). This alone beats the old −1.0724884625.
* **Not in Lean:** the headline −0.88336, which rests on the Python checker, and the step from fermion operators to the coefficient table, which is also checked only in Python.

## 5. Novelty

No priority is claimed. The method is the known sum-of-squares/bootstrap approach (Han 2020 and the reduced-density-matrix literature). I did not
search systematically for other certified bounds at this filling.

## 6. Files

| File | Bytes | SHA-256 (first 16) | Role |
|---|---:|---|---|
| `verify_opus07_exact.py` | 15691 | `61f411ed6995922d` | exact checker |
| `run_r4.py` | 1257 | `0e7f4f99a8459ee6` | three-mode runner |
| `claim.json` | 301 | `c56e82ba3bcca536` | claimed values |
| `cert_main.json.gz` | 291273 | `3aa8b21dbb1f4b06` | headline certificate |
| `cert_lean_instance.json.gz` | 5556 | `9dfe928ccc1659af` | small certificate, same operator set as the Lean instance |
| `R4.txt` | 1504 | `b63bbb9ff3b8416e` | checker output and hashes |
| `HubbardDopedLowerBound.lean` | 69445 | `8bd2dbc2bd1bd365` |  |
| `lakefile.toml` | 122 | `5acaec908da7870b` |  |
| `lean-toolchain` | 25 | `8fb7c58358b1b6d4` |  |
| `lean_receipt.txt` | 631 | `01cd66661fa05a54` | its output |
| `lean_run.sh` | 774 | `6be130755c8df02a` | build and `leanchecker` script |
| `mkreport.py` | 5145 | `a1cc35d51568f0f3` | report generator |
| `report.in` | 6613 | `a7f115e09411736c` | report template |
| `ed_8.txt` | 51 | `feee65f63da5e828` | 8-site diagonalization |
| `ed_10.txt` | 100 | `16042a8b141e8562` | 10-site diagonalization |
| `sanity.txt` | 471 | `976d70346e35d67e` | comparison with known energies |
| `search/build.py` | 12202 | `844dcfb209a0cf14` | floating-point search code, not trusted |
| `search/ed.py` | 2289 | `4cbd4fc32f6433bd` | floating-point search code, not trusted |
| `search/finalize.py` | 3537 | `00e0099683d97587` | floating-point search code, not trusted |
| `search/ipm.py` | 7830 | `afb0e887d655c351` | floating-point search code, not trusted |
| `search/lean_export.py` | 3382 | `15c55441b8c547f8` | floating-point search code, not trusted |
| `search/lean_module.py` | 2929 | `755a7f5254b2e127` | floating-point search code, not trusted |
| `search/run.py` | 3557 | `6e757b5abbfb8c0a` | floating-point search code, not trusted |
| `search/sanity.py` | 581 | `3382c1f3007ffbd3` | floating-point search code, not trusted |
| `search/t1.py` | 6111 | `52c1755abf618a8a` | floating-point search code, not trusted |

Full hashes are in `SHA256SUMS`.

Sources: [Han, arXiv:2006.06002](https://arxiv.org/abs/2006.06002) (Table 2), [LeBlanc et al., arXiv:1505.02290](https://arxiv.org/abs/1505.02290) (Table V). The 3×3 value is quoted from Door 80's `hubbard_sources.md` and was not rechecked.
