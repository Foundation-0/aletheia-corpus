# Claims Ledger — `SliceRankBehrendChasm`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #03, #06, #07, and #19 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Universal Full Slice-Rank Theorem: cyclic addition tensor on Z/mZ (ALL m >= 1) and cyclic 3-AP tensor on Z/(2h+1)Z (ALL odd m) have FULL slice rank m over EVERY field F of ANY characteristic | Lean 4.35.0 kernel (`exists_nonzero_in_kernel`, `lower_triangular_rank_ge`, `cyclic_add_tensor_full_slice_rank`, `cyclic_3ap_tensor_full_slice_rank`) | Kernel-proved |
| C2 | Exact Ellenberg-Gijswijt dimensional onset: n=4 for p=3 (45 < 81), n=2 for p=5 (18 < 25), p=7 (45 < 49), p=11 (84 < 121), p=13 (135 < 169) | Lean 4.35.0 kernel (`eg_onset_certified`) | Kernel-proved |
| C3 | Universal Behrend sphere 3-AP-freeness, zero-carry Kronecker lifts, exact Cauchy-Schwarz Keleti sqrt(S) penalty, and Salem-Spencer envelope inequalities | Lean 4.35.0 kernel (`behrend_sphere_3ap_free`, `kronecker_lift_3ap_free`, `keleti_sqrt_S_penalty`, `salem_spencer_envelope_bounds`) | Kernel-proved |
| C4 | Exact pre-asymptotic cyclic additive-energy spectral flip: Cantor T_3 (314 < E_rand) -> T_4 (1840 > E_rand) -> T_5 (10658 > E_rand) and Behrend N=343 (66) -> N=2197 (603) | Lean 4.35.0 kernel (`cantor_energy_spectral_flip`) | Kernel-proved |
| C5 | Independent Python exact verification of EG monomial counts, Cantor/Behrend additive energies, and Salem-Spencer inequalities | Independent Python oracle (`scripts/verify_slicerank_behrend.py`) | Computationally cross-checked (100% match) |
