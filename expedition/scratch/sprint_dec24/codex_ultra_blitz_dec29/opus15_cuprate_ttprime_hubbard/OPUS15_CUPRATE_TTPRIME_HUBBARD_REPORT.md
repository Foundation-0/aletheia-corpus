# OPUS-15: exact lower bounds for the doped t-t'-U Hubbard model on the infinite square lattice

## 1. Result

`H = -t Σ_<ij>,s (c†_is c_js + h.c.) - t' Σ_<<ij>>,s (c†_is c_js + h.c.) + U Σ_i n_i↑ n_i↓`, with `t = 1`, `U = 8`, density `n = 7/8`.

Every translation-invariant state on ℤ² has energy per site `e ≥ B`:

| t' | exact bound `B` | denominator | decimal, rounded down |
|---|---|---|---|
| **-1/5** | `-10269171417025832604750499 / 12089258196146291747061760` | 5·2^81 | **-0.849445950315** |
| **-1/4** | `-8238762450893512026926083 / 9671406556917033397649408` | 2^83 | **-0.851868071352** |
| **+1/5** | `-269073466601664868292271 / 302231454903657293676544` | 2^78 | **-0.890289419702** |
| 0, new certificate | `-4138173705709097433413873 / 4835703278458516698824704` | 2^82 | **-0.855754265185** |
| 0, OPUS-09 certificate | `-4178090731359259806605745 / 4835703278458516698824704` | 2^82 | -0.864008912617 |

* The exact Python verifier proves all five. **The Lean sources are written but have never been compiled** (section 6).
* The OPUS-09 fraction is recovered exactly. The new `t' = 0` bound is higher by 0.008254647432, and higher than Han's floating-point `K = 7` value (-0.867) by 0.011245734.

## 2. Two points where the brief does not hold

**The benchmark energy at `t' = -1/5` is about -0.745, not -0.78 to -0.79.** I found no source for the brief's figures.

| source | t' | E per site | rigorous for the infinite lattice? |
|---|---|---|---|
| Pfaffian backflow, 32×32 torus (Chen 2026, quoted in [arXiv:2611.16430](https://arxiv.org/abs/2611.16430), Table 1) | -0.2 | -0.74569(1) | no |
| MR-nVAFQMC, 32×32 torus (same table) | -0.2 | -0.7476(37) | no |
| NN-fPEPS, 32×32 torus (same table) | 0 | -0.75677(1) | no |
| AFQMC / DMRG (LeBlanc et al., [arXiv:1505.02290](https://arxiv.org/abs/1505.02290), Table V) | 0 | -0.766(1) / -0.759(4) | no |
| Han `K = 7` lower bound ([arXiv:2006.06002](https://arxiv.org/abs/2006.06002), Table 2) | 0 | -0.867 | numerical |

Reference 2611.16430 uses the same sign convention as this report. I did not find a published value for `t' = -1/4`, and I did not find the energies of the Simons Collaboration 2020/2024 papers.

The bound at `t' = -1/5` is therefore **0.104 per site below** the best numerical estimate, about 14 %. It is rigorous, but not tight.

**The bounds do not prove `e(-1/5) ≠ e(+1/5)` in the thermodynamic limit.** The two lower bounds differ by 0.0408, but different lower bounds do not imply different energies. That would need an upper bound at `+1/5` below -0.8494, and the energies are not expected to lie that low. What is proved exactly is the asymmetry on the open 2×2 cluster with 3 electrons: `E0(+1/5) < -2.447309654447 < -2.225462227993 < E0(-1/5)`.

## 3. Sign convention

`-t' (c†c + h.c.)` with `t' = -1/5` is `+1/5 (c†c + h.c.)`. The dispersion is `ε(k) = -2t(cos kx + cos ky) - 4t' cos kx cos ky`. Checks (`checks/convention.log`, `checks/solver_U0.log`, floating point, separate from the certificates):

* The real-space bond list on 3×3 to 6×6 tori has the spectrum `ε(k)` to 1e-12. With `t'` flipped the difference would be 1.6 or more on the 4×4 torus.
* Many-body diagonalisation at `U = 0` agrees with filled levels on the open 2×2, open 4×2 and √8×√8 clusters.
* `E(t', N=3) = E(-t', N=5) + U(3-4)` holds on the 2×2 cluster at `U = 8`.
* The solver itself at `U = 0` stays just below the free-fermion energy for each sign. A flipped sign would put the `-1/5` bound (-1.5804) above the true `+1/5` energy (-1.6801).

| t' | solver bound, U = 0 | free fermions, n = 7/8 |
|---|---|---|
| -1/4 | -1.5765 | -1.5609 |
| -1/5 | -1.5804 | -1.5644 |
| 0 | -1.6253 | -1.6078 |
| +1/5 | -1.6982 | -1.6801 |

The verifier builds the Hamiltonian from its bond list and rejects a changed sign or a changed bond.

## 4. Certificates

* **Operators:** 125 orbits of operators `E(D) c_r` with up to five fermion operators, chosen by one joint pruning of a 150-orbit family solved at `t' = ±1/5`. In a small test at `t' = -1/5`, two-site strings on diagonal bonds helped most (+0.0067).
* **Symmetry:** translations, C4v (five irreps), SU(2) spin and U(1) charge. Two sectors, ten blocks, sizes 125, 63, 108, 78 and 186.
* **Positivity:** integer factors `L Lᵀ` with every pivot a positive integer. This is `LDLᵀ` with `D = L_ii²`.
* **Scale:** `5·2^78` for `±1/5` and `2^80` otherwise, so that the Hamiltonian is integral.
* **Size:** 408 to 416 kB per compressed file, below the 500 kB limit.
* **Memory:** every solver process ran under a hard cgroup cap (6 GiB for the first exploratory runs, 2 to 2.9 GiB afterwards). The final solves and roundings used 0.85 to 1.4 GiB each.

### Corollaries

* **Interval in t'.** `e` is concave in `t'`, being an infimum of linear functions. The chord between two certified bounds is therefore a rigorous bound in between, e.g. `e(t') ≥ -0.855754265185` for all `t'` in `[-1/4, 0]`.
* **Electron doping.** The particle-hole map gives `e(t', 9/8) = e(-t', 7/8) + 1` at `U = 8`. Hence `e(t'=-1/5, n=9/8) ≥ 0.109710580298`.

## 5. Verification

`verify_cuprate_ttprime_hubbard.py` uses only the standard library, integers and `Fraction`. It re-derives 126000 + 51840 operator products and all Ward identities from the anticommutation relations.

* **3× R4** (`-I -B`, `-I -O -B`, `-I -B -W error`): exit code 0, 0 bytes of stderr, identical stdout, SHA-256 `82e3b537b30e7a30ec262688580390335d37bf57cd6291835ad7457fee9c1370`. No `assert`, no float literal, no use of `float`. Wall time 168 s with all three modes running at once on a busy machine.
* **Mutations:** 353 of 353 rejected, 70 or 71 per certificate. They include a flipped `t'`, dropped or misplaced diagonal bonds, `B + 2^-30`, `B` plus one unit of the numerator, density 9/8, dropped Ward identities, changed pivots and broken CAR signs.
* **Corrupted files:** 8 of 8 rejected with exit code 1 and empty stderr (`checks/bad_inputs.log`).

### Sandwich

Open clusters with fixed electron number tile the plane at density 7/8, and hopping between clusters averages to zero. Their exact Rayleigh quotients are rigorous upper bounds for the infinite lattice:

| t' | lower bound | upper bound, 2×2 (N = 3, 4) | upper bound, 4×2 (N = 7) |
|---|---|---|---|
| -1/4 | -0.851869 | -0.446279 | -0.546292 |
| -1/5 | -0.849446 | -0.443212 | -0.546446 |
| 0 | -0.855755 | -0.455598 | -0.550772 |
| +1/5 | -0.890290 | -0.470943 | -0.571011 |

The upper bounds are weak. They exclude a sign or normalisation error but do not measure how tight the lower bounds are.

For orientation only, Lanczos runs on the 4×4 torus with 14 electrons (`checks/torus44.log`), stopped after 70 iterations and **not converged**, give per site -0.73982 at `t' = +0.00`, -0.74780 at `t' = -0.20`, -0.81321 at `t' = +0.20`. These lie above the lower bounds, but a finite torus is not a state of the infinite lattice and gives no bound for it.

## 6. Lean 4.37.1 sources: ready to build, not built

No `lake`, `leanchecker` or `lean` was run.

* Nine core modules are byte-identical to the OPUS-09 modules that passed `leanchecker`.
* `Hubbard/Diag.lean` is new and holds the only new proofs: the Hamiltonian with `t'`, the diagonal-bond moment, and the final comparison. The checker functions are unchanged; the diagonal term enters through one more call of the existing `step`. **It may need small repairs**, most likely in three `grind` calls named in `lean/README.md`.
* `TpM15` (`t' = -1/5`) and `TpM14` (`t' = -1/4`) are generated: 22 pair, 2 Ward, 1 symmetry and 1 diagonal segment each. `lean/tools/simulate.py` evaluated every kernel statement in Python. All are true, and the claimed numerator is the smallest that passes. This tests the data, not the proofs.
* Negative controls and axiom listings are in `lean/dev/`.

## 7. Scope

* The bounds hold for the infinite lattice because the identity is averaged over translations. They come from a finite operator set (up to five fermion operators, sites within distance 5 of the origin), so better bounds exist.
* That the ground-state energy at fixed density is the infimum over translation-invariant states is the standard averaging argument. It is not formalised.
* Nothing here says anything about stripes or d-wave order.
* **Priority is not established.** A short search found no rigorous lower bound with `t' ≠ 0` for this model. It was not exhaustive.

## 8. Files and reproduction

| path | content |
|---|---|
| `verify_cuprate_ttprime_hubbard.py`, `cert_*.json.gz` | verifier and five certificates |
| `R4.txt`, `r4.sh` | parity receipt with full output, and its script |
| `checks/` | sign convention, solver at `U = 0`, corrupted inputs, 4×4 torus |
| `lean/` | Lean sources; start with `lean/README.md` |
| `search/` | solver, rounding, generators (not trusted) |
| `SHA256SUMS` | hashes of the deliverables |

```
python3 -I -B verify_cuprate_ttprime_hubbard.py            # all five certificates
python3 -I -B verify_cuprate_ttprime_hubbard.py tm1_5      # one certificate
sha256sum -c SHA256SUMS
```
