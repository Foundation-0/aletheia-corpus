# Track S181 (`EXP-Q75a/b/c`) — Higher-Dimensional Lifts of $\varphi$, Golden Polytopes ($H_3$, $2I \subset S^3$, $E_8$ Icosian), & Plastic Ratio $\phi_d$ Stage-1 Report

- **Track / Preregistration:** `TRACK-S181` / [`PREREG_W22_GOLDEN_POLYTOPES.json`](PREREG_W22_GOLDEN_POLYTOPES.json) (`SHA-256: 4c0caa66477b06d6a01d4bf845c759d42be372452d78a922263dc9cc3b3af7f3`, locked prior to execution)
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`SHA-256: 889f5c4bdde912ddfd23f7a02228c58de11dbd4ff339e28a0244aea0dd341d2e`, `deterministic_payload_sha256: 6dc73fe6c130d8bcb8da540cd5e3b2d9e5c6cb1e4a72e1b0dd32ca37e4b6da04`)
- **Governance & Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), wall-clock **`258.681 s` (`4.31 min <= 10 min`)**, `0` bare `assert`s, `WEIGHTS = 0` inside `expedition/` (read-only cache/release reads), zero numerology (Law-5 exact algebra), `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_SELECTIVE`** (`EXP-Q75a = PROMOTE_TO_STAGE2`, `EXP-Q75b = KILL_FALSIFIED`, `EXP-Q75c = PROMOTE_TO_STAGE2`).

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Sub-Experiment | Gate | Oracle Class | Hypothesis Tested | Key Measured Result | Verdict |
|---|---|---|---|---|---|
| **`EXP-Q75a`** | `KG-G0` | `exact` (`0` floats) | Exact $\mathbb{Q}(\sqrt{5})$ `120` unit icosians $2I \subset S^3$, `120 x 120` group closure, spherical **11-design**, Moody–Patera $2I \cup \varphi\cdot 2I \leftrightarrow E_8$, & `SOP-16` heritage | `120/120` unit norms, `14,400/14,400` closure, $H_3$ `60`-elt quotient, $2I$ **11-design** (`t<=11` exact, `t=12` fails `133/4096 != 33/1024`) vs `D_4` **5-design** vs `B_4` **3-design**, `240/240` $E_8$ bijection ($\det G_8 = 1/1$) | **`PROMOTE_TO_STAGE2`** |
| **`EXP-Q75b`** | `KG-G1` | `sampled` | `>= 15%` iso-bit MSE cut vs **both** `B_4` and `D_4` on real `Qwen2.5-1.5B` (`34` mats) & `HoloSphere-V4` (`54` mats) with `<= 4 KiB` decode LUT | **FALSIFIED:** On `1.75 bpw`, `H4_600cell` beats `B_4`/`D_4` on `HoloSphere-V4` (`+40.38%` / `+28.69%`), yet cuts `D_4` by only **`+6.95% < 15%`** on `Qwen2.5-1.5B`; on `2.00 bpw`, loses **`-7.21%`** to `B4_Cartesian_2bit` on `HoloSphere-V4`; on `4.50 bpw`, `A16`/`D4`/`E8` dominate by `2.9x–6.2x` | **`KILL_FALSIFIED`** |
| **`EXP-Q75c`** | `KG-G2` | `sampled` + exact moments | `>= 25%` ES variance cut vs i.i.d. Gaussian AND `>= 10%` vs `H_4` (`Block-Hadamard`) on non-quadratic/quartic curvature at $P \in [8, 60]$ | **PASSED (`d=4`):** `D4_24Cell` (`P=12,24,60`) cuts quartic variance **`100.0%`** vs Gaussian & `H_4` (`99.93%–99.94%` on deg-6); `H4_600Cell_2I` (`P=60`) hits exact **`0.0`** variance (`100.0%` cut vs both AND `D_4` `19.8` on deg-6); `d=64` hits `CS-06` `P<d` wall where `Plastic_PhiD_QMC` leads | **`PROMOTE_TO_STAGE2`** |

---

## 2. `EXP-Q75a`: Exact $\mathbb{Q}(\sqrt{5})$ Certificate (`0` Floats, `1.723 s`)

Constructed entirely over exact `(a + b*sqrt(5))/c` (`QSqrt5`) and `fractions.Fraction`:

- **Binary Icosahedral Group $2I \subset S^3$ (`120` vertices of 600-cell):** `8` axis $(\pm 1, 0, 0, 0)$ + `16` $(\pm \frac{1}{2})^4$ + `96` even permutations of $(0, \pm \frac{1}{2}, \pm \frac{\varphi}{2}, \pm \frac{\varphi^{-1}}{2})$. Verified `120/120` norms $\|q\|^2 = 1$, identity, $q^{-1} = \bar{q}$, and exhaustive **`14,400/14,400`** quaternion multiplication closure.
- **Exact Subgroup Tower & 3D $H_3$ Quotient:** Verified $Q_8 \;(8) \triangleleft 2T \cong D_4 \;(24) \subset 2I \;(120)$ (`5` left cosets partitioning `120`; $Q_8$ normal in $2T$ but not normal in $2I$), and exact $SO(3)$ quotient $2I/\{\pm 1\} \cong I \cong A_5$ (`60` matrices over $\mathbb{Q}(\sqrt{5})$ preserving the `12`-vertex $(\pm \varphi, \pm 1, 0)$ cyclic $H_3$ icosahedron).
- **Exact Spherical $t$-Design Hierarchy (All Monomials Tested Against Exact Rational $S^3$/$S^7$ Integrals):**

| Polytope | Sphere | Vertices | Exact Strength $t$ | First Failing Degree | Exact Failing Witness (`[exponents]`: Design vs Integral) |
|---|---|---:|---:|---:|---|
| **`B4_hypercube`** | $S^3$ | `16` | **`3`** | `4` | `[0,0,0,4]`: `1/16` vs `1/8` |
| **`Q8_cross_polytope`** | $S^3$ | `8` | **`3`** | `4` | `[0,0,0,4]`: `1/4` vs `1/8` |
| **`D4_24cell_2T`** | $S^3$ | `24` | **`5`** | `6` | `[0,0,0,6]`: `3/32` vs `5/64` |
| **`H4_600cell_2I`** | $S^3$ | `120` | **`11`** | `12` | `[0,0,0,12]`: `133/4096` vs `33/1024` (`0` $\sqrt{5}$ terms for $t \le 11$!) |
| **`E8_240roots_S7`** | $S^7$ | `240` | **`7`** | `8` | `[0,0,0,0,0,0,0,8]`: `19/2560` vs `1/128` |

- **Exact Moody–Patera / Elser–Sloane Bijection ($2I \cup \varphi \cdot 2I \leftrightarrow E_8$):** All `240` vectors satisfy $\langle v, v \rangle_{E_8} = 2$, exact root histogram `{-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}`, `8` Bourbaki-ordered simple roots with Bareiss $\det(G_8) = 1/1$, and an explicit $\mathbb{Q}$-linear bijection onto the `240` canonical $E_8 = D_8 \cup (D_8 + \frac{1}{2}^8)$ roots preserving all `28,920` inner products.
- **Plastic Ratio Minimal Polynomials:** Exact integer companion matrices satisfy $C_{\phi_d}^{d+1} = C_{\phi_d} + I$ and $\det(C_{\phi_d}) = (-1)^d$ for $d \in \{1, 2, 3, 4, 7, 8\}$.
- **`SOP-16` Historical-Heritage Interposition (`Bayt al-Ḥikma` / `Track S36` vs `Foundation-0/incentre-lattices`):** Girih 5-fold Islamic tilings (Topkapı Scroll, Darb-i Imam 1453 CE; `Track S36`) inhabit $\frac{1}{2}\mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$, $\cos 36^\circ = \varphi/2$), which is forbidden periodic periodicity in $\mathbb{R}^2, \mathbb{R}^3, \mathbb{R}^4$ by crystallographic restriction yet embeds periodically into unimodular $E_8 \subset \mathbb{R}^8$ via $2I \cup \varphi \cdot 2I$. By contrast, `Foundation-0/incentre-lattices` (`4.8.8` dual of tetrakis square tiling, $\mathrm{CaB}_6$ framework) inhabits $\mathbb{Z}[\sqrt{2}]$ (silver ratio $\delta_S = 1 + \sqrt{2}$, $p4m$ periodic) — periodic in 2D/3D, yet lacking spherical 11-design isotropy.

---

## 3. `EXP-Q75b`: Real `Qwen2.5-1.5B` & `HoloSphere-V4` Codebook + Track S174 Audit (`240.313 s`)

Evaluated read-only (`0` syndrome errors across `SiliQuant A_16` `Qwen2.5-1.5B` and `HoloSphere-V4 15M`) across all **`22` `s179-prep` residual spikes + `12` isotropic controls (`34` `Qwen2.5-1.5B` matrices, `g=128`)** and **all `54/54` `HoloSphere-V4 15M` matrices (`g=32`)**:

| Tier & Method | `Qwen` 22 Spikes MSE (`cos_r4`, `s_rank`) | `Qwen` 34 Combined MSE | `HoloSphere-V4` 54L MSE | FP16 LUT (B) | Enc / Dec Ops/Wt | $2^B$ Slot Waste | Track S174 Class |
|---|---:|---:|---:|---:|---:|---:|---|
| **`1.75b`: `B4_Hypercube_Gain`** | `0.303757` (`0.199`, `109.3`) | `0.298380` | `0.232690` | `16` | `3 / 2` | `0/1` | `SILICON_VIABLE` |
| **`1.75b`: `D4_24cell_Gain`** | `0.208090` (`0.190`, `124.2`) | `0.207301` | `0.194550` | `202` | `8 / 3` | `1/16` | `SILICON_VIABLE` |
| **`1.75b`: `H4_600cell_1shell`** | `0.197078` (`0.199`, `115.3`) | `0.192902` | `0.138728` | `960` | `150 / 2` | `1/16` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`1.75b`: `H4_BlockH4_600cell_1shell`** | `0.197085` (`0.199`, `115.0`) | `0.192856` | `0.138724` | `960` | `152 / 4` | `1/16` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`1.75b`: `E8_Icosian_Gain`** | `0.276232` (`0.191`, `119.0`) | `0.276218` | `0.270124` | `3,968` | `250 / 3` | `1/16` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`2.00b`: `B4_Cartesian_2bit`** | `0.138122` (`0.206`, `105.0`) | `0.134726` | **`0.088461`** | `8` | `3 / 1` | `0/1` | `SILICON_VIABLE` |
| **`2.00b`: `D4_24cell_10shell`** | `0.200973` (`0.189`, `124.2`) | `0.200558` | `0.190314` | `212` | `10 / 3` | `1/16` | `SILICON_VIABLE` |
| **`2.00b`: `H4_600cell_2shell`** | `0.116193` (`0.195`, `127.3`) | `0.114157` | `0.094835` | `964` | `152 / 3` | `1/16` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`2.00b`: `H4_600cell_PhiShell`** | `0.120351` (`0.196`, `124.6`) | `0.117866` | `0.092359` | `964` | `152 / 3` | `1/16` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`2.00b`: `A16_BlockH4_2bpw`** | `0.097511` (`0.183`, `141.1`) | **`0.097522`** | `0.113738` | **`0`** | `6 / 2` | `0/1` | **`SILICON_VIABLE`** |
| **`2.00b`: `E8_Lattice_Ball_2bpw`** | `0.097508` (`0.183`, `139.9`) | `0.097512` | `0.118622` | **`910,096`** | `16 / 6` | `8655/65536` | **`GALACTIC_GEOMETRY`** |
| **`4.50b`: `B4_Unrot_RTN_45bpw`** | `0.007185` (`0.197`, `135.0`) | `0.006932` | **`0.002966`** | `0` | `1 / 1` | `0/1` | `SILICON_VIABLE` |
| **`4.50b`: `B4_BlockH4_RTN_45bpw`** | `0.006002` (`0.188`, `139.4`) | `0.005926` | `0.003666` | `0` | `3 / 2` | `0/1` | `SILICON_VIABLE` |
| **`4.50b`: `D4_Lattice_45bpw`** | `0.002953` (`0.182`, `140.8`) | `0.002954` | `0.003337` | `0` | `8 / 5` | `0/1` | `SILICON_VIABLE` |
| **`4.50b`: `H4_600cell_2Stage_45bpw`** | `0.017591` (`0.203`, `126.6`) | `0.017105` | `0.012757` | `992` | `304 / 4` | `16369/16384` | `DECODE_VIABLE_ENCODE_HEAVY` |
| **`4.50b`: `E8_Lattice_45bpw`** | **`0.002765`** (`0.182`, `141.0`) | **`0.002765`** | `0.003122` | `0` | `18 / 6` | `0/1` | `SILICON_VIABLE` |
| **`4.50b`: `SiliQuant_A16_BlockH4`** | `0.009356` (`0.780`, `2.5`) | `0.006787` | `0.016728` | **`0`** | `4 / 2` | `0/1` | **`SILICON_VIABLE`** |

### Why `KG-G1` Is Honestly `KILL_FALSIFIED`
1. **The $\chi_4$ Radial vs Angular Tradeoff:** On `HoloSphere-V4` (whose weights/blocks are more rotationally uniform), `H4_600cell_1shell` cuts `1.75 bpw` MSE by `+40.38%` vs `B_4` and `+28.69%` vs `D_4`. On real `Qwen2.5-1.5B`, however, $\chi_4$ radial dispersion allows `D4_24cell_Gain` (`24` dirs $\times$ `5` radii) to stay within **`+6.95%` (`< 15%`)** of `H4_600cell_1shell`. At `2.00 bpw`, scalar 4-level Lloyd-Max `B4_Cartesian_2bit` (`0.0885`, `8 B` LUT) actually beats `H4_600cell_2shell` (`0.0948`) by `7.21%` on `HoloSphere-V4`, while `A16_BlockH4_2bpw` (`0.0975`, `0 B` LUT, pure `LOP3+POPC`) beats `H4_600cell_2shell` (`0.1142`) on `Qwen2.5-1.5B`! At `4.50 bpw`, spherical-shell 600-cell (`0.0171`) falls `2.9x–6.2x` behind volumetric lattices (`B_4`, `D_4`, `E_8`).
2. **`s179-prep` `22` Spikes Diagnosis:** The packed `SiliQuant_A16_BlockH4` checkpoint has `mean_cos_max_r4 = 0.7796` (`stable_rank = 2.486`) on the `22` spikes due to its SharedNorm/QuadLPT global scaling recipe — ALL standard group-128 quantizers (`B4_BlockH4_RTN_45bpw`, `D4_Lattice`, `E8_Lattice`, `A16_BlockH4_2bpw`, `H4_600cell`) collapse `mean_cos_max_r4` to `0.18–0.21` (`stable_rank = 105–141`).
3. **Track S174 Silicon Cost:** `E8_Lattice_Ball_2bpw` explicit codebook LUT is **`910,096 B` (`889 KiB >> 4 KiB`, `GALACTIC_GEOMETRY`)**, while `H4_600cell` incurs `1/16` (`8/128`) $2^B$ slot waste (`S106` Thm 25), `150–304` encode MACs/wt, and irrational $\frac{1 \pm \sqrt{5}}{4}$ coordinates incompatible with `0 B`-LUT integer `LOP3+POPC` SWAR.

---

## 4. `EXP-Q75c`: Spherical-Design & Plastic-Ratio $\phi_d$ ES Perturbation Variance (`16.645 s`)

Measured across `10` seeds $\times$ `20` trials = `200` evaluations per configuration (`P in {8, 12, 24, 60}`, matching `S175d` `LoRA-ES`):

| `(dim, P)` | Landscape | `IID_Gaussian` Var | `H4_BlockHadamard` Var | `D4_24Cell` Var | `H4_600Cell_2I` Var | `E8_Icosian` Var | `Plastic_PhiD_QMC` Var | Cut vs Gauss / `H_4` (Winner) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `(4, 12)` | Quartic ($\kappa=25$) | `125,602.1` | `199.2` | **`0.0`** | `39,534.8` | — | `23,778.2` | **`+100.0%` / `+100.0%` (`D_4`)** |
| `(4, 12)` | Deg-6 + Softmax | `22,867,824.4` | `145,141.5` | **`97.2`** | `2,948,956.4` | — | `1,823,870.4` | **`+100.0%` / `+99.93%` (`D_4`)** |
| `(4, 60)` | Quartic ($\kappa=25$) | `22,590.4` | `43.6` | **`0.0`** | **`0.0`** | — | `3,113.1` | **`+100.0%` / `+100.0%` (`2I` / `D_4`)** |
| `(4, 60)` | Deg-6 + Softmax | `4,137,078.1` | `31,283.1` | `19.8` | **`0.0`** | — | `233,366.8` | **`+100.0%` / `+100.0%` (`2I` beats `D_4` too!)** |
| `(8, 60)` | Quartic ($\kappa=25$) | `203,714.9` | `73,950.8` | `216,877.5` | `109,479.3` | **`71,334.2`** | `89,559.2` | `+64.98%` / `+3.54%` (`E_8`) |
| `(8, 120)` | Deg-6 + Softmax | `34,742,466.7` | `7,209,316.8` | `23,392,140.6` | `121,911,832.1` | **`0.0`** | `9,140,204.0` | **`+100.0%` / `+100.0%` (`E_8`)** |
| `(64, 60)` | Quartic ($\kappa=25$) | `46,241,887.7` | `40,920,011.6` | `122,576,232.2` | `55,394,378.9` | `53,879,926.4` | **`39,503,573.7`** | `+14.57%` / `+3.46%` (`Phi_64` QMC, `cos=0.7201`) |
| `(64, 60)` | Deg-6 + Softmax | `215,569,860,573` | `175,548,081,009` | `527,599,837,013` | `238,807,466,510` | `231,208,171,459` | **`174,223,866,379`** | `+19.18%` / `+0.75%` (`Phi_64` QMC, `cos=0.7193`) |

### Structural Law-5 Mechanism & `CS-06` Dimensionality Wall
1. **Why Higher Designs Annihilate Non-Quadratic ES Variance (When Complete):** Antithetic ES cancels $O(\sigma^2)$ even terms, leaving $\frac{\sigma^2}{6} T[u,u,u]\, u$ — a **degree-4 moment** of $u$! `H4_BlockHadamard` (`3`-design) has orientation-dependent 4th moments, whereas `D_4` (`5`-design, $P=12$) zeroes quartic $\sigma^2$-term variance (`100.0%` cut) and **`2I` (`11`-design, $P=60$)** zeroes **both** quartic and degree-6/8/10 variance (`19.8 -> 0.0` over `D_4`!).
2. **Subsampling & `P < d` Obstruction (`CS-06`):** Drawing $P < |X|/2$ random pairs from `2I` or `D_4` breaks the 2-design orthogonality $\frac{1}{P}\sum u_p u_p^\top = I_d$, explaining why `(4, 12)` `2I` loses to `H_4` and why in `(64, 60)` ($P < D = 64$) block-tiled polytopes fail `KG-G2` (`P >= D(D+1)/2 = 2,080` required for a global 4-design in $\mathbb{R}^{64}$), while **`Plastic_PhiD_QMC` ($\phi_{64}^{65} = \phi_{64} + 1$) achieves the best variance and highest cosine SNR (`0.7201`)**! Thus spherical designs belong on **exact rank-4 (`d=4`, $P=12$ `D_4` / $P=60$ `2I`) per-factor LoRA ES slices**, NOT unfactored `D >> P` spaces.

---

## 5. Verification Provenance & File Digests

- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--selftest`, `--check STAGE1_VERDICT.json`, and `test_s181_stage1.py` (`5/5 OK`) verified bit-identical across all 3 isolated modes (`0` bare asserts, `0` floats in `EXP-Q75a`, `0` `__pycache__`, `0` personal path literals).
- **Audit Check:** `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors PASS`.

| File | Role | SHA-256 |
|---|---|---|
| `PREREG_W22_GOLDEN_POLYTOPES.json` | Locked preregistration (`EXP-Q75a/b/c`) | `4c0caa66477b06d6a01d4bf845c759d42be372452d78a922263dc9cc3b3af7f3` |
| `s181_golden_polytopes.py` | Pure-$\mathbb{Q}(\sqrt{5})$ exact oracle + `EXP-Q75b/c` suite | `9fcdf5134ac9b0a4925973a2b8baafe2bc3c89a1793002e4b0f15db0cb4cc427` |
| `test_s181_stage1.py` | R1–R5 must-fail, AST-purity, & tamper verification suite | `f8107dbacee54ab59d4e4c7fce64eb4a5fcab18ed2fa5f99eda108da69788629` |
| `STAGE1_VERDICT.json` | Deterministic Stage-1 verdict & full telemetry (`6dc73fe6...`) | `889f5c4bdde912ddfd23f7a02228c58de11dbd4ff339e28a0244aea0dd341d2e` |
| `STAGE1_REPORT.md` | This Stage-1 technical report | *(recorded in final receipt)* |
