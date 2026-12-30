# Kagome spin-1/2 Heisenberg antiferromagnet: exact-arithmetic lower bound on the ground-state energy per site

H = Σ_⟨ij⟩ S_i·S_j, two bonds per site, e₀ = lim E₀(N)/N.

## 0. Outcome

| Claim | Value | How it is checked |
|---|---|---|
| Main bound, infinite lattice | **e₀ ≥ −447865601/1000000000 = −0.447865601** | `verify_opus11_exact.py`, integers and fractions only; the step from the certificate to e₀ uses a paper proof (section 2) |
| Smaller certificate, infinite lattice | e₀ ≥ −0.451638801 | same verifier, 12-site star |
| Lean theorem, every L × L torus with L ≥ 3 | E₀ ≥ −0.4781 per site | Lean 4.37.1 kernel, `import Init` only |

What was **not** reached, and how this differs from the brief:

- The targets −0.445, −0.441, −0.440 and −0.4395 were not reached.
- This is not the first certified bound, and not the strongest one. The strongest I found is −0.446080 (controlled floating point, open pull request, unreviewed). Among certificates checked entirely in exact arithmetic, the strongest I found before this one is −0.449032.
- The main certificate is not an operator sum-of-squares identity. It is a matrix inequality combined with an entropy inequality (weak monotonicity). There is therefore no "zero remainder" line for it; the residual is an exactly computed matrix shown to be positive definite.
- The Lean theorem covers the −0.4781 cluster bound only. **The main bound is not formalised in Lean.**
- The brief quotes −0.4401 to −0.4395 from Kull–Schuch–Dive–Navascués (PRX 14, 021008). The full text of arXiv:2212.03014 does not contain the word "kagome"; its benchmark table lists one-dimensional chains. I found no source for those numbers, so they are not used as a benchmark.

## 1. Comparison

| Bound on e₀ | Value | Kind |
|---|---|---|
| Anderson, single triangle | −1/2 | exact |
| Lean theorem here, 7-spin cluster | −0.4781 | Lean kernel |
| Raikos–Capponi–Alet, 29 sites (arXiv:2602.12998) | −0.475194 | published numerics |
| Door 80 (`../door80_manybody_thermodynamic_sdp`), 12-site star | −0.466471 | exact |
| Misguich–Bernu, 24 sites (cond-mat/0407277, note 29) | −0.454976 | numerics |
| 19-site public certificate (avonlabs) | −0.452310 | exact rational −7588503/16777216 |
| 12-site star here | −0.451639 | exact arithmetic + entropy inequality |
| open-math-agents PR #344906 | −0.449032 | exact integer, unreviewed |
| **14-site cluster here** | **−0.447865601** | exact arithmetic + entropy inequality |
| open-math-agents PR #382474 | −0.446080 | controlled floating point, unreviewed |
| DMRG estimate (Depenbrock et al., arXiv:1205.4858) | −0.4386(5) | estimate, not a bound |
| Yan–Huse–White (arXiv:1011.6114) | < −0.4332 | variational upper bound |

Differences for the main bound: 

- Anderson −1/2: this bound is higher by 0.052134
- Door 80, −0.466471: this bound is higher by 0.018605
- Misguich–Bernu −0.454976: this bound is higher by 0.007110
- 19-site rational certificate: this bound is higher by 0.004444
- PR #344906, −0.449032265: this bound is higher by 0.001167
- PR #382474, −0.446080: this bound is lower by 0.001786
- DMRG central value −0.4386: this bound is lower by 0.009266

The other projects' values are as stated by their authors; I did not rerun their checkers.

**Credit.** The entropy method for this problem was learned from open-math-agents PRs #359114 and #382474; it goes back to Poulin–Hastings (arXiv:1012.2050) and Fawzi–Fawzi–Scalet. The clusters, code and certificates here were made independently. The repository `wjw12/openrsi-triangle-network-energy-bounds` has a licence that excludes use by Claude; only its README was read and none of its code or data was used.

## 2. Why the certificate implies the bound

**Setup.** Take a ground state of a large torus and average it over lattice translations, the point group D6 and spin rotations. The averaged state ρ has the same energy and all these symmetries. Let C = B ∪ {c}, and let R be the half-turn about c. It is a lattice symmetry, and R(B) does not meet C (checked by the verifier).

1. *Entropy.* Weak monotonicity (Lieb–Ruskai) gives S(Bc) + S(R(B)c) ≥ S(B) + S(R(B)). By symmetry both sides are doubled copies, so S(ρ_C) ≥ S(ρ_B).
2. *Energy.* Let K = Σ_b w_b S_b1·S_b2 + Σ_k (Z_k − image of Z_k), with b over nearest-neighbour bonds of C and Σ w_b = 2. Each image is by a lattice symmetry, so Tr ρ_C K = E, the energy per site.
3. *Certificate.* For a symmetric matrix L on B, β > 0 and rational e, the verifier checks

   **Tr_c exp(L⊗1 − β(K − e)) ⪯ exp(L).**

4. *Conclusion.* Put G = L⊗1 − β(K − e). Relative entropy decreases under partial trace and the logarithm is operator monotone, so D(ρ_C‖e^G) ≥ D(ρ_B‖Tr_c e^G) ≥ D(ρ_B‖e^L). Expanding, −S(C) − Tr ρ_C G ≥ −S(B) − Tr ρ_B L, that is β(E − e) ≥ S(C) − S(B) ≥ 0. Hence E ≥ e on every torus large enough to hold C ∪ R(B), and e₀ ≥ e.

**Rounding.** Matrix exponentials are computed in 89-bit fixed point (degree-15 Taylor, then repeated squaring) with a bound on every truncation. If the exponents are known to within δ_G and δ_L in operator norm, e is lowered by (δ_G + δ_L)/β; the verifier does this before printing. Exponential errors are subtracted from the gap matrix before it is factorised.

**Gap matrix.** For each spin sector the verifier forms exp(L) − Tr_c exp(G) − (all error charges), computes an integer Cholesky factor with strictly positive pivots, and checks that the exact remainder is dominated by the diagonal shift.

## 3. Symmetry reduction, sizes and progression

- SU(2): Schur–Weyl duality. Rotation-invariant operators on n spins are combinations of site permutations and act on Young path spaces labelled by 2S. No cluster point-group reduction is used in the exact verifier.
- D6 and translations enter through the identities Z_k − image(Z_k) and through the half-turn R.

| Cluster | Blocks on C, by 2S = 0, 2, 4, … | Blocks on B, by 2S = 1, 3, 5, … |
|---|---|---|
| 12-site star | 132, 297, 275, 154, 54, 11, 1 | 132, 165, 110, 44, 10, 1 |
| 14 sites (star and one outer triangle) | 429, 1001, 1001, 637, 273, 77, 13, 1 | 429, 572, 429, 208, 65, 12, 1 |

Progression. All rows except the four marked "exact" or "Lean" are floating-point optima and prove nothing by themselves.

| Relaxation | Bound per site |
|---|---|
| single triangle | −0.5 |
| 7 sites, two-spin terms | −0.47800 (Lean: −0.4781) |
| 7 sites, products of up to 3 swaps | −0.4756 |
| 9 sites, two-spin terms | −0.4730 |
| 9 sites, two-swap words | −0.4711 |
| 9 sites, all words up to 4 swaps | −0.4710 |
| 9 sites plus ground-state condition ω(O†[H,O]) ≥ 0 on the central triangle | −0.4710 (no gain) |
| 12-site star, cluster only (Door 80, earlier work) | −0.466471 (exact) |
| entropy, 8 sites | −0.49935 |
| entropy, 10 sites | −0.4627 |
| entropy, 12-site star | −0.4516336; certificate −0.451638801 (exact) |
| entropy, 14 sites | ≈ −0.447806; certificate −0.447865601 (exact) |

A second 14-site shape was stopped before it converged and gives no bound.

## 4. Exact verification

**14-site certificate (`--main`):** 6864 strictly positive pivots. All three modes passed with byte-identical output.

| Mode | exit code | stderr bytes | stdout SHA-256 | seconds |
|---|---|---|---|---|
| `python3 -I -B` | unrecorded | 0 | `30ddfa609d896d79d3d05c471f12bcb95279d991a166fe39efbd0e10b14a8f4c` | 421 |
| `python3 -I -O -B` | 0 | 0 | `30ddfa609d896d79d3d05c471f12bcb95279d991a166fe39efbd0e10b14a8f4c` | 422 |
| `python3 -I -B -W error` | 0 | 0 | `30ddfa609d896d79d3d05c471f12bcb95279d991a166fe39efbd0e10b14a8f4c` | 469 |

The exit code of the first mode was not recorded, because that run was started directly and not through `run_r4.py`. Its output ends in `PASS`, which the verifier prints only after every check has succeeded.

Total exponent error charge < 2^-64; included in the bound.

**12-site certificate and mutations (`--star`):** 1848 strictly positive pivots. All three modes passed with byte-identical output.

| Mode | exit code | stderr bytes | stdout SHA-256 | seconds |
|---|---|---|---|---|
| `python3 -I -B` | 0 | 0 | `3d905c9de2492694404d6addb3ef0a587900fda0fd5cb5fad507a9bcc2a60cd7` | 122 |
| `python3 -I -O -B` | 0 | 0 | `3d905c9de2492694404d6addb3ef0a587900fda0fd5cb5fad507a9bcc2a60cd7` | 289 |
| `python3 -I -B -W error` | 0 | 0 | `3d905c9de2492694404d6addb3ef0a587900fda0fd5cb5fad507a9bcc2a60cd7` | 61 |

Total exponent error charge < 2^-68; included in the bound.

Verifier SHA-256 `f67cc86dbac09db592493489b05fa3eac50f6893482cdb08ae2e59eb931fc99f`; syntax-tree scan: asserts 0 float-literals 0 float-calls 0.

**Mutations of the 12-site certificate: 8 of 8 rejected.**

| Change | Reason for rejection |
|---|---|
| e raised by 10⁻⁴ | nonpositive pivot gap 1 |
| one bond weight negated | bond weights |
| one site moved | sites |
| two image sites exchanged | overlap is not a lattice symmetry |
| one entry of L changed by 1 | nonpositive pivot gap 1 |
| sign of all Z flipped | nonpositive pivot C2 sign |
| β doubled | nonpositive pivot C0 sign |
| sign of L flipped | nonpositive pivot C2 sign |

Pivots are computed by the verifier and are not stored in the certificate, so there is no "edit a pivot" mutation; the matrices they come from are edited instead. The mutations were run on the 12-site certificate only, because each run on the 14-site one takes minutes.

**Independent check:** exact diagonalisation of the 12-site torus (`search/ed12.py`, floating point) gives E₀/N = −0.453740, the value used below.

**The sanity check suggested in the brief does not apply as stated.** It asks for B ≤ E₀(12)/12 on the 12-site torus, which is −0.45374. The main bound is higher than that, and there is no contradiction: the 14-site cluster and its half-turn image do not fit on that torus, so the certificate says nothing about it. The checks that do apply are B < −0.4332, the rigorous variational value, and B < −0.4386; both hold. The verifier enforces the second one.

Floating-point code in `search/` only finds the certificates. The verifier does not import it.

## 5. Lean 4.37.1

`lean/KagomeHeisenberg.lean`, 782 lines, 80 theorems, `import Init` only. A search for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `partial` finds nothing.

```lean
theorem kagome_energy_bound (L : Nat) (hL : 3 ≤ L) (ψ : Cfg → Int) :
    4 * (-4781) * ((3 * (L * L) : Nat) : Int) * normSq L ψ ≤ 10000 * energy4 L ψ
```

`energy4 L ψ` is 4⟨ψ, Hψ⟩ on the L × L kagome torus with 3L² spins, written with 4 S_a·S_b = 2P_ab − 1. So ⟨ψ, Hψ⟩ ≥ −0.4781 · 3L² · ⟨ψ, ψ⟩.

- The proof places 12 rotated copies of a 7-spin cluster in every cell. The kernel evaluates the positivity certificate of the cluster operator (blocks `block_0` to `block_7`, by magnetisation, size at most 35) with `decide +kernel`. It then checks that the translated copies add up to H: weight 120000 on each of the six bonds, −5256 on the identity terms, 0 on everything else.
- The theorem is stated for integer wave functions. H is a real matrix, so real and complex amplitudes and the limit L → ∞ follow by scaling, density and taking real and imaginary parts. That last step is not formalised.

The full build at 20:36 took 53 s with exit code 0. The record below, from `lean_receipt.txt`, is a later run on the unchanged source, so its build step was cached.

```text
lock acquired 20:58:07 MemAvailable=12GiB gpu=2MiB
Build completed successfully (5 jobs).
lake build rc=0 seconds=0
'Kagome.kagome_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kagome.cluster_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kagome.chk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kagome.cert_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kagome.weight_rest' depends on axioms: [propext, Classical.choice]
leanchecker --fresh rc=0 seconds=139
```

`leanchecker --fresh` passed: every declaration was replayed by the kernel in a fresh environment.

## 6. Files

All in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos`:

| Path | Role |
|---|---|
| `verify_opus11_exact.py` | exact verifier; no argument runs everything, `--main` and `--star` run the two halves |
| `cert_main14.json.gz`, `cert_star12.json.gz` | certificates |
| `run_r4.py`, `R4.txt`, `r4/` | three-mode runner, summary and raw outputs |
| `lean/KagomeHeisenberg.lean`, `lean/lakefile.toml`, `lean/lean-toolchain` | Lean project |
| `lean/run.sh`, `lean_receipt.txt` | guarded build script and its record |
| `search/` | floating-point search code, logs and working data; not trusted, not needed for checking |
| `SHA256SUMS` | hashes |

For a pull request, leave out `search/*.pkl`, `search/*.cur`, `lean/.lake`, `lean/head.lean`, `lean/mid.lean`, `lean/tail.lean`, `lean/wait_run.sh` and `opus11_kagome.log`. No commit was made.
