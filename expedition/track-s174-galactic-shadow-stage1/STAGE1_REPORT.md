# Track S174 — Stage-1 Rapid Kill-Gate Report (`EXP-Q60a/b`: Galactic Crossover-Horizon $N^*$ & `CS-09` Adjoint Dual)

- **Track / Preregistration:** `TRACK-S174` / `PREREG-W22-GALACTIC-SHADOW` (`SHA-256 = 8145a7c7bbc25a14ba0cc38d0866e9884f8459ea5bb0a8af6713f14fdbc0565f`)
- **Source Portal:** `scratch/wave22/portal_lipton_galactic/DOSSIER_GALACTIC_ALGORITHMS.md` (`Portal 209`, Lipton & Regan) + `Foundation-0/cave-expedition#31` + `Foundation-0/continuum` + `Foundation-0/aletheia` (`CS-09`, `⧅`, `⫩`)
- **Execution Discipline:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), pure-`fractions.Fraction` / `int` (`0` floats anywhere), `0` bare `assert`s, `WEIGHTS = 0`.
- **Runtime:** `EXP-Q60a = 5399097/200000 ms`, `EXP-Q60b = 9831967/500000 ms` (`<= 10 min` cap).

## 1. Stage-1 Kill-Gate Verdicts

| Arm / Gate | Hypothesis Tested | Exact Result | Verdict |
|---|---|---|---|
| **`EXP-Q60a` (`KG-A1`)** | Pure-Q $N^*(A,B)$ across Lipton + stack pairs, `⧅` erasure shadow, & `CS-09` dual | `14/14` exact matches; `⧅` `dim_dark=1`, `r_cross=1`; `CS-09 <-> CS-Galactic` duality=`True` | **`PROMOTE_TO_STAGE2`** |
| **`EXP-Q60b` (`KG-B1`)** | Executable `detect_galactic_shadow` gate + Lipton-DeMillo-Sayward (1978) mutation coupling | Boundary `N*=11` (`11/10`)=`True`; R5 rejections `5/5`; LDS `M1=10/10` (`1/1`), `M2=41/41` (`1/1`) | **`PROMOTE_TO_STAGE2`** |
| **Overall Stage-1** | Combined Disposition (`EXP-Q60`) | Ready for Stage-2 pure-`Init` `Lean 4.36.0` + `aletheia diagnose` integration | **`PROMOTE_TO_STAGE2`** |

## 2. Exact Pure-Q Crossover Portfolio (`EXP-Q60a` — `14` Real Pairs)

| Pair ID | Expected | Observed | `log2(N*)` Range (`Q`) | `N_phys` `log2` Range (`Q`) | `R_dom(N_phys)` (`Q`) |
|---|---|---|---|---|---|
| `williams_23727_vs_stothers_23737_halving` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[1000/1, 1001/1]` | `[266/1, 266/1]` | `None` |
| `pass_omega_9_4_vs_strassen_q28c` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[6906285000000000000000/1, 6906285000000000000000/1]` | `[266/1, 266/1]` | `None` |
| `strassen_hybrid_vs_cubed_gemm_sm86` | `TERRESTRIAL_CROSSOVER` | `TERRESTRIAL_CROSSOVER` | `[10/1, 11/1]` | `[15/1, 16/1]` | `None` |
| `dickson_10x_cw_vs_cubed_gemm_8gib` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[17/1, 18/1]` | `[15/1, 16/1]` | `None` |
| `harvey_vanderhoeven_nlogn_vs_schonhage_strassen` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[713739807325663489766475852620783120641/1, 713739807325663489766475852620783120641/1]` | `[36/1, 36/1]` | `None` |
| `karatsuba_vs_schoolbook_limbs` | `TERRESTRIAL_CROSSOVER` | `TERRESTRIAL_CROSSOVER` | `[5/1, 6/1]` | `[12/1, 12/1]` | `None` |
| `aks_sorting_network_vs_batcher_bitonic` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[79/1, 79/1]` | `[31/1, 31/1]` | `78/31` |
| `aks_primality_vs_aprcl_deterministic` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[18446744073709551616/1, 18446744073709551616/1]` | `[36/1, 36/1]` | `None` |
| `aks_primality_vs_miller_rabin_nondominance` | `NO_ASYMPTOTIC_ADVANTAGE` | `NO_ASYMPTOTIC_ADVANTAGE` | `N/A` | `[14/1, 14/1]` | `None` |
| `finite_fourier_vs_fwht_256` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[10/1, 10/1]` | `[8/1, 8/1]` | `None` |
| `siliquant_voronoi_asymptotic_vs_a16_lop3_popc` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[21/1, 22/1]` | `[15/1, 16/1]` | `18889/3456` |
| `holosphere_v4_cayley_su2_sfast_vs_dense_kv` | `TERRESTRIAL_CROSSOVER` | `TERRESTRIAL_CROSSOVER` | `[2/1, 3/1]` | `[13/1, 13/1]` | `3/4096` |
| `holosphere_high_overhead_rf_vs_dense_attention` | `GALACTIC_SHADOW` | `GALACTIC_SHADOW` | `[20/1, 20/1]` | `[17/1, 17/1]` | `1048576/131073` |
| `cs29_ephemeral_worker_vs_inline_coordinator` | `TERRESTRIAL_CROSSOVER` | `TERRESTRIAL_CROSSOVER` | `[2/1, 3/1]` | `[5/1, 6/1]` | `23/128` |

## 3. `CS-09` <-> `CS-Galactic` Adjoint Duality & Lipton-DeMillo-Sayward Coupling (`EXP-Q60b`)

- **Dark-Mode Shadow (`OP-02` `⧅`):** Eliminating hidden-constant/hardware modes `(1, 2)` via Schur pushforward `M ⧄ B` yields `[[4/1]]` (erasing off-diagonal dark coupling), while `⧅` exposes `dim_dark = 1` (`ker M_BB = span{(-1, 1)}`) and `r_cross = 1` (`coupling_map = [[-2/1]]`).
- **Adjoint Scale-Inversion Duality (`u = 1/N`):** `CS-09` (`[1, M]` with `M=3 < N_crit=4`: `BF16` `eta_3 = 3/254 < 9/542`, collapses at `S=4` `eta_4 = 4/253 > 1/362`) is order-dual under `u = 1/N` to `CS-Galactic` (`[N*, inf)` with `N*=10 > N_phys=8`: `8^2 < 9*9`, crosses only at `10^2 > 9*11`).
- **Lipton-DeMillo-Sayward (1978) <-> `aletheia mutate` (`⫩`):** Competent-Programmer `M_1` achieves `10/10` (`100%`) kill rate; Coupling-Effect `M_2` achieves `41/41` (`1/1`), with `len(m2_survivors) = 0`.
