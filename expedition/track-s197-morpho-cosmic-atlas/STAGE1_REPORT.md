# Track S197 (`EXP-Q93`): Non-Acoustic Natural Pattern Operators Atlas (Stage-1 CPU Probe)

- **Overall Verdict:** `PASS` | **Prereg SHA-256:** `dcc3a9e189f9df5258e981dfdc700098c3f393cffeeaa6aa4cba3ba785eebd1a` | **Verdict SHA-256:** `7f7212cbe3428e7294f564f3d879412175930fa1cdcdb9a2225c696a889afe20`
- **Resource Audit:** CPU-only (`pytorch_imported=False`), peak RSS `0.3611 GiB < 1.5 GiB`
- **Multi-Domain Coverage:** `9` real public datasets ingested (`9` beat matched nulls at `p < 0.01`).

## 1. Source Provenance Table (Public Unauthenticated Only, Zero CAPTCHA Bypass)
| Domain / Portal | Status | Records | License | SHA-256 (prefix) | Notes |
|---|---|---:|---|---|---|
| Cosmic_Planck_2018_CMB | `OK` | 2507 | ESA Planck Legacy Archive / NASA IRSA Public Release 3 | `ccf3113604020536` | l1=232 (D=6651.8), l2=522 (D=2868.8), l3=785 (D=2750.0), odd/even D1/D2=2.319 |
| Cosmic_GWOSC_GW150914_LIGO | `OK` | 131072 | GWOSC Open Data (CC-BY-4.0 / LIGO-Virgo-KAGRA) | `fefe871730610946` | H1+L1 4kHz strain (GWTC total events=391); inspiral chirp M_c_est=64.8 M_sun, H1-L1 peak |r|=0.627 |
| Cosmic_CHIME_FRB_Catalog1 | `OK` | 600 | CHIME/FRB Open Data Public Release | `affd86573fee8fe9` | Galactic NE2001 DM vs csc|b| corr r=0.872, median DM=505.4 pc/cm^3 |
| Ocean_NOAA_NDBC_Spectral_Buoys | `OK` | 160 | US Government Public Domain (17 USC 105 / NOAA NDBC) | `04827f9c7f48,3c8` | 5 real buoys (46042,46050,41013,51001,44013); Phillips/JONSWAP tail beta=3.36, log-log R2=0.785 |
| Planetary_Saturn_Rings_and_JPL_Ephemeris | `OK` | 46 | NASA PDS Ring-Moon Systems Node & JPL Solar System Dynamics | `ff787193955c,52c` | 7 ring gap/edge radii vs 60 moon Lindblad radii (mean_rel_err=0.00137); Io-Eu-Ga Laplace err=1.70e-08 |
| Planetary_Galileo_Europa_Magnetometer | `OK` | 18580 | NASA PDS PPI (GO-J-MAG-3-RDR-HIGHRES-V1.0) | `e3ace7d41ba4,015` | E4 R2=0.506, E14 R2=0.511 (induced subsurface ocean response) |
| Jupiter_Juno_JIRAM_Polar_Vortices | `OK` | 15 | CC-BY-4.0 (Zenodo 22943111 / NASA Juno JIRAM PJ4) | `cf8949c650cb3666` | Extracted from PJ4_north_r4_1961_1961_lon_lat_vx_vy_vor_v0.mat, PJ4_south_r4_1961_1961_lon_lat_vx_vy_vor_v0.mat: North=9 vortices, South=6 vortices |
| Bio_NOAA_ITRDB_Tree_Rings | `OK` | 39 | US Government Public Domain / NOAA NCEI Paleoclimatology | `c08f7f25616e,cd8` | 5 chronologies (ca535.rwl, ca528.rwl, az510.rwl, co509.rwl, co511.rwl), 39 x 256-yr segments; R/S Hurst=0.746 vs shuffled=0.550 |
| Bio_Leaf_Venation_BEL_and_FEV | `OK` | 18 | CC-BY-4.0 (Zenodo 4008361 LeafVeinCNN BEL + Zenodo 13300782 FEV) | `96a6ff81,afae017` | BEL_reticulate=10 (loop_dens=0.125, cut_surv=0.943 vs MST 0.400), FEV_open_fern_gym=8 (loop_dens=0.000) |
| Bio_Butterfly_Smithsonian | `OK` | 40 | CC0-1.0 (Smithsonian Institution / huggan) | `92176c4942bd01a5` | Decoded 40 pinned butterfly wing specimens (128x128 gray) |
| Bio_Bird_Plumage_MVZ_Zenodo5230685 | `OK` | 4 | CC0 (Museum of Vertebrate Zoology / Zenodo 5230685) | `5485ff8e091e,ae8` | Decoded 4 avian plumage specimen photographs (128x128 gray) |
| Bio_Tree_Bark_BarkVN50 | `OK` | 24 | Public Research Dataset (BarkVN-50 / Voxel51) | `98d2e553,22e0c8c` | Decoded 24 real bark texture specimens; elastic buckling anisotropy & k* |

## 2. `KG-MC-1` — Cross-Domain Real Datasets vs Matched Adversarial Nulls (`p < 0.01`)
- **Status:** `PASS` (`9/9` real tests `p < 0.01`)

| Domain Test | Status | Key Observed Metric | Null Mean | Perm p | Passed |
|---|---|---|---|---:|---|
| `planck_cmb_bao` | OK | `comb=0.5101` (`ell=[232, 522, 785]`) | `0.0088` | `0.0050` | `True` |
| `gwosc_gw150914` | OK | `|r_H1L1|=0.627`, `Mc=64.8 M_sun` | `0.186` | `0.0050` | `True` |
| `chime_frb_cat1` | OK | `r(DM_gal, csc|b|)=0.872` | `-0.000` | `0.0010` | `True` |
| `ndbc_ocean_waves` | OK | `beta=3.360` (`R2=0.785`) | `0.034` | `0.0010` | `True` |
| `saturn_lindblad` | OK | `rel_err=0.00137`, `Laplace=1.70e-08` | `0.01472` | `0.0050` | `True` |
| `galileo_europa_mag` | OK | `E4_R2=0.506`, `E14_R2=0.511` | `0.000` | `0.0050` | `True` |
| `itrdb_tree_rings` | OK | `H_RS=0.746`, `d2tau=0.0807` | `0.550` | `0.0010` | `True` |
| `fev_leaf_veins` | OK | `loop_dens=0.125` vs fern `0.000` | `0.000` (MST) | `0.0020` | `True` |
| `bio_turing_2d` | OK | `p_band=0.0010`, `p_lap_kurt=0.0010` | `matched_2d` | `0.0010` | `True` |

## 3. `KG-MC-2` — Direct Operator Transfer to Our Stack
- **Overall `KG-MC-2` Status:** `PASS`
- **2(a) Turing Band-Pass in `Track S196` 4.0 bpw Atlas:** PDE best `d=16`: `T2_DCT_II` (`32.78 dB`, `Slepian - Had.16.3 = +1.32 dB`); `d=64`: `T2_DCT_II` (`37.03 dB`).
- **2(b) Juno JIRAM Polygons vs `point-charges`:** North `8+1` swath (`n=9`) `Riesz_E1=323.219` (swath null `562.829`, `p=0.0010`; matched-ring opt `260.083` vs `1064.269`, `p=0.0010`); South `5+1` swath (`n=6`) `Riesz_E1=115.570` (swath null `190.579`, `p=0.0260`; matched-ring opt `105.233` vs `368.535`, `p=0.0010`).
- **2(c) Leaf Kirchhoff Optimal-Transport `alpha`-Crossover:** `static_alpha_0.50_tree_regime` (`betti_1=0`, cut survival `0.000`) vs `fluctuating_sinks_alpha_0.65_reticulated` (`betti_1=1`, cut survival `0.484`).

## 4. `KG-MC-3` — Pure-Q (`0`-Float) Exact Arithmetic, `SOP-16` Heritage & R5 Controls
- **Status:** `PASS` | `pure_q_zero_float=True` | R5 Controls Caught: `5/5`
- **Galilean Laplace `1:2:4` Residual:** `0` (phase `1/2` turns); Kirchhoff Cut Survival: `1/2 vs 0`
- **`SOP-16` Exact Ratios:** al-Bīrūnī `R = 28167341479/2200` cubits (`within_1_cubit=True`), Ibn al-Haytham rational roots `0`, al-Fārābī comma `531441/524288`
