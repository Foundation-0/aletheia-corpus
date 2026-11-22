# Staged Issue Proposals & Draft PR Bodies (`aska-physical/funi-floors` & `Foundation-0/incentre-lattices`)

- **Governance Compliance (`aska-physical/dock#8 @ 59294c76` & Zero-Collision Policy):**
  1. **One issue before code:** `aska-physical/funi-floors` directly addresses existing open Issues `#1` & `#3` (with a scoped companion issue/comment proposal below before opening the Draft PR); `Foundation-0/incentre-lattices` includes a dedicated scoped issue proposal below before opening the Draft PR.
  2. **Receiving-side pass/fail checkers:** Both add-only studies ship zero-float, zero-bare-`assert` (`-O`-safe) pure-Python-stdlib checkers that fail bad designs and pass valid designs.
  3. **Strict claim labeling (`dock#8`):** Every `funi-floors` output is explicitly labeled **`MODEL` / `CHECKER`** (exact pure-$\mathbb{Q}$ algebra) — never a bench measurement (Issue `#3` explicitly notes final sleeve length & wedge angle await physical pull-out bench tests).
  4. **Zero collision:** Both branches are strictly add-only under `studies/` (`0` edits to `verify.py`, `results/certificate.json`, `radius_ratio.py`, `borides_ideal.py`, or `.github/`, `0` overlap with `funi-floors` `-O` fix or `incentre-lattices` `#105`/`#109`).

---

## 1. `aska-physical/funi-floors` (`origin/main @ 00eba18ceea0adf6`)

### 1A. Ready-to-Post Companion Issue / Comment Proposal (`aska-physical/funi-floors`, bridging `#1` & `#3`)

**Title:** `Model/Checker study for #1 & #3: exact-Q half-span checkerboard thrust eccentricity, MEP-web diagonal bracing, and carbon end-interlock Volkersen anchor pull`

**Body:**
> Complementing open Issues `#1` (asymmetric half-span checkerboard live load) and `#3` (700 kN/rib carbon end-interlock), this proposal adds a standalone, zero-float, zero-bare-`assert` (`-O`-safe) pure-$\mathbb{Q}$ receiving-side **`MODEL` / `CHECKER`** study under `studies/checkerboard-bracing-and-interlock-audit/` without touching `verify.py` or `results/certificate.json`:
> 1. **Issue `#1` (9 m $\times$ 3 m cassette, $f = 0.285\text{ m}$, $q_{\text{perm}} = 2.91\text{ kPa}$, half-span $15/0\text{ kPa}$):**
>    - Direct 2-hinged parabolic arch equilibrium gives exact quarter-span moment $M(L/4) = w_{\text{asym}} L^2 / 64 = 3645/64\text{ kN}\cdot\text{m}$ ($\approx 56.95\text{ kN}\cdot\text{m}$), exact crown moment $0$, horizontal thrust $H = 84321/76\text{ kN}$, and thrust-line eccentricity $e(L/4) = 285/5552\text{ m}$ ($\approx 51.33\text{ mm}$).
>    - On an un-ribbed `55 mm` shell (`half-depth = 27.5 mm`, `kern = 9.17 mm`), thrust exits the physical section (**`FAIL`**); on a `380 mm` ribbed cassette (`kern = 63.33 mm`), thrust stays inside the middle-third kern (**`PASS`**), with exact inter-cassette shear key demand $V_{\text{key}} = 405/8\text{ kN}$ (`50.625 kN`).
>    - Exact-$\mathbb{Q}$ Maxwell–Calladine rank-nullity on a `4`-bay MEP web strip (`verify.py:109-110,280-282`) contrasts unbraced Vierendeel cutouts (`4` floppy modes, `0` global shear energy) against alternating half-density (`2` floppy modes, `2` shear energy), full single-45° (`0` floppy modes, statically determinate), and full X-bracing (`0` floppy modes, `4` self-stresses).
> 2. **Issue `#3` (`700 kN` per rib end, `400 mm` carbon sleeve, `40 mm` holes, $\alpha = 4$, `260 kN`/pin, `1,200 kN` intact rib tear):**
>    - Single `480 kN` collar-dowel baseline falls short by exact `220 kN` (`480 < 700 kN`).
>    - Uniform `4`-pin sleeve (`175 kN` average) peaks at `275 kN > 260 kN` under exact symmetric discrete Volkersen shear-lag (**`FAIL`**).
>    - End-dense graded `4`-pin sleeve (`[1/6, 2/3, 1/6]` bays) cuts lead-pin load to exact `245 kN <= 260 kN` with `720 kN >= 700 kN` net rib tear capacity (**`PASS`**, zero extra holes).
>    - Over-perforated `6`-pin sleeve (`80 mm` bays) drops net ligament fraction to `2/5` (`480 kN < 700 kN` rib tear, **`FAIL`**).
>
> *(All results remain strictly labeled `MODEL` / `CHECKER`; per Issue `#3`, final sleeve length and wedge angle still await physical pull-out bench tests.)*

### 1B. Ready-to-Post Draft PR Body (`studies/checkerboard-bracing-and-interlock-audit @ 121139dc`)

**Title:** `studies: add exact-Q checkerboard bracing and carbon end-interlock audit`

**Body:**
> Add-only companion **`MODEL` / `CHECKER`** study under `studies/checkerboard-bracing-and-interlock-audit/` addressing Issues `#1` and `#3` (`4` files added, `+1,100/-0`, `0` existing files touched, `0` `.github/` diffs; base `main @ 00eba18ceea0adf6`, head `121139dcc87fd7b6fd025b4a95c57643b3b9205e`).
>
> ### What This Study Certifies (Pure Python Stdlib Exact $\mathbb{Q}$, Zero Floats, Zero Bare `assert`s)
> - **Part A — Half-span `15/0 kPa` checkerboard arch thrust-line (`Issue #1`) & MEP web bracing (`verify.py:109-110,280-282`):**
>   - `symmetric_15_15_unribbed_shell_passes`: `M(L/4) = 0`, `M(L/2) = 0`, inside middle-third kern (**`PASS`**).
>   - `asymmetric_15_0_unribbed_55mm_shell_fails`: exact `M(L/4) = 3645/64 kN·m`, `e(L/4) = 285/5552 m` ($\approx 51.33\text{ mm}$) exits both middle-third kern and `27.5 mm` shell half-depth (**`FAIL`**).
>   - `asymmetric_15_0_ribbed_380mm_cassette_passes`: `285/5552 m <= 19/300 m` (`63.33 mm` kern, **`PASS`**), exact shear key demand `405/8 kN`.
>   - `mep_web_rigidity_comparison` (`4` bays): `unbraced` (`4` floppy, `0` shear energy) $\to$ `alternating_half` (`2` floppy, `2` shear energy) $\to$ `full_octagonal_45` (`0` floppy, `0` self-stresses, **`PASS`**) $\to$ `full_x_45` (`0` floppy, `4` self-stresses, **`PASS`**).
> - **Part B — Carbon end-interlock Volkersen receiving gate (`Issue #3`, `700 kN/rib`):**
>   - `single_480kN_dowel_shortfall_kN = "220"` (`480 < 700 kN`).
>   - `uniform_4pin_sleeve_volkersen_fails`: uniform `175 kN` passes naive check, but exact Volkersen peaks at `275 kN > 260 kN` (**`FAIL`**).
>   - `graded_end_dense_4pin_sleeve_passes`: `[200/3, 800/3, 200/3] mm` bays reduce lead-pin load to exact `245 kN <= 260 kN` with `720 kN >= 700 kN` rib tear capacity (**`PASS`**, zero extra holes).
>   - `over_perforated_6pin_sleeve_tear_fails`: net ligament `2/5` drops rib tear capacity to `480 kN < 700 kN` (**`FAIL`**).
>
> ### Verification Receipts
> - **4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `--standalone --json` bit-identical SHA-256 `c881f2aad4702264c9d2d7348722c17e616090c2b752cde263d31f418a012475` (`cmp -s` exact vs `funi_floors_bio_certificate.json`); `--check` `OK` (`payload_sha256=0b9e4a6f6792a849...`, `certificate_sha256=8b921aa37859d60d...`); `test_funi_floors_bio_r5.py` `3/3 OK` (`0` skipped) in all 4 modes.
> - **Mutation & hygiene gates:** `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`50/50` (`100.0%`) KILLED** (`0` survived, `truncated=False`); exhaustive AST `BoolOp` sweep: **`4/4` (`100.0%`) KILLED**; `aletheia v2.0.0 audit-check studies/checkerboard-bracing-and-interlock-audit --strict-ancestors --safety-scan PASS` (`4` files, `2/2` R4, `0` bare asserts/CRLF/leaks/pycache/safety; includes explicit `bit_length() <= 1329` cap and strict 64-lowercase-ASCII-hex digest check before `hmac.compare_digest`).
> - **Evidence label (`dock#8`):** Strictly `MODEL` / `CHECKER` (not a bench measurement).

---

## 2. `Foundation-0/incentre-lattices` (`origin/main @ 2d374fff2a59cc93`)

### 2A. Ready-to-Post Issue Proposal (`Foundation-0/incentre-lattices`)

**Title:** `Exact-Q & Q[sqrt(2), sqrt(3)] certification of the rhombic-dodecahedron pyramid insphere (hole/ball = 1, UB12 x_ideal = 1/6), Maraldi optimality, and pinned 3D tension-only prestress`

**Body:**
> Currently, `results/radius-ratio/radius_ratio.py:73,134,153` computes pyramid inspheres (`d_F`, `r`, `D`, `hole/ball`) via float64 `scipy.optimize.linprog` and `ConvexHull`, and `research/chemistry/borides_ideal.py:59-78` prints `UB12` ideal coordinates in float64. For the rhombic dodecahedron (`14` vertices, `24` edges, `12` faces), every single step admits a short, zero-float exact algebraic certificate:
> 1. **Exact Primal–Dual Farkas LP Certificate (replaces `scipy.optimize.linprog` for RD):** With cube vertices `(±1,±1,±1)` and octahedron vertices `(±2,0,0)` permutations, face normals `n_F` (`|n_F|^2 = 2`) and adjacent ridge-wall normals `w_k = n_g - n_F` (`|w_k|^2 = 2`) give exact dot center $d_F = \frac{2}{3} n_F$, exact equal base & wall slacks `2/3`, exact $r^2 = 2/9$, $D^2 = 8/9 = 4 r^2$, dual Farkas multipliers $\lambda_{\text{base}} = 1/3$ and $\lambda_{\text{wall}} = 1/6$ ($\times 4$) satisfying $\frac{1}{3} n_F + \frac{1}{6} \sum w_k = 0$ identically, exact `hole/ball = 1`, exact `UB12 x_ideal = 1/6`, `24` exact kissing contacts ($4 r^2 = 8/9$), and `42` non-adjacent pairs bounded below by $16/9 = 8 r^2$ (`0` overlaps), plus exact integer `H1` mirror reflections $v' = v - (v \cdot w) w$.
> 2. **Exact Calculus-Free $\mathbb{Q}[\sqrt{2},\sqrt{3}]$ Maraldi Optimality:** Certifies $S_{\text{maraldi}} = \frac{3}{2}\sqrt{2} < S_{\text{flat}} = \frac{3}{2}\sqrt{3}$ ($S_{\text{maraldi}}^2 / S_{\text{flat}}^2 = 2/3$, $\cos\theta = -1/3$) and strict rational-perturbation positivity $1 + 8x^2 - 4x\sqrt{2} > 0$ using zero floats (citing Maraldi 1712 / Fejes Tóth 1964).
> 3. **Exact `PR #109` Maxwell-Trace Contrast:** Certifies the unpinned `14`-vertex RD Maxwell-trace obstruction ($\sum \omega_e |e|^2 = 72\,\omega_{\text{rd}} \ne 0$ for $\omega_{\text{rd}} > 0$) alongside a pinned-boundary `38`-cable tension-only 3D RD web ($\omega_{\text{rd}}=1, \omega_{\text{cube}}=1, \omega_{\text{oct}}=2$) with exact zero force residual and strictly PD $\Omega_{\text{int}}$ Sylvester inertia `(14, 0, 0)` vs compression control `(0, 14, 0)`.
>
> **Proposed add-only study:** Add a pure-Python-stdlib zero-float certifier under `studies/maraldi-rhombic-dodecahedron-exact/` (`0` existing files edited, `0` overlap with `#105`/`#109`).

### 2B. Ready-to-Post Draft PR Body (`studies/maraldi-rhombic-dodecahedron-exact @ 22e7ce9b`)

**Title:** `studies: add exact-Q and Q[sqrt(2),sqrt(3)] Maraldi rhombic-dodecahedron certifier`

**Body:**
> Add-only zero-float, zero-external-dependency exact algebraic certifier under `studies/maraldi-rhombic-dodecahedron-exact/` (`4` files added, `+1,244/-0`, `0` existing files touched, `0` overlap with `#105`/`#109`, `0` `.github/` diffs; base `main @ 2d374fff2a59cc93`, head `22e7ce9bd69c0b716f6a3951fa352b6a506ebc90`).
>
> ### What This Study Certifies (Pure Python Stdlib Exact $\mathbb{Z}/\mathbb{Q}$ & $\mathbb{Q}[\sqrt{2},\sqrt{3}]$, Zero Floats, Zero Bare `assert`s)
> - **Part A — Exact RD Geometry, `H1` Mirror Walls & Farkas Pyramid-Insphere LP Duality (`radius_ratio.py:73,134,153`, `borides_ideal.py:59-78`):**
>   - Exact `14V / 24E / 12F` (`\chi = 2`), edge$^2 = 3$, orthogonal face diagonals `8:4` ($\sqrt{2}:1$), Maraldi obtuse cosine `-1/3`, dihedral normal cosine `1/2`, all `24` `H1` ridge mirror reflections preserving vertices identically.
>   - Exact primal + Farkas dual optimality certificate ($d_F = \frac{2}{3} n_F$, $r^2 = 2/9$, $D^2 = 8/9$, $D^2/r^2 = 4$, `hole/ball = 1`, `UB12 x_ideal = 1/6`, `24` exact kissing contacts, `min_non_adjacent_dist_squared = 16/9`, `0` overlaps).
> - **Part B — Calculus-Free $\mathbb{Q}[\sqrt{2},\sqrt{3}]$ Maraldi Surface-Area Optimality (Maraldi 1712 / Fejes Tóth 1964):**
>   - Exact field multiplication & sign decision certify $\Delta S = \frac{3}{2}(\sqrt{3} - \sqrt{2}) > 0$, $S_{\text{maraldi}}^2 / S_{\text{flat}}^2 = 2/3$, and strict positivity of $1 + 8x^2 - 4x\sqrt{2}$ across rational apex perturbations $x \ge 0$.
> - **Part C — Unpinned Maxwell-Trace Obstruction (`PR #109`) vs. Pinned 3D Tension-Only RD Web:**
>   - Unpinned trace `72 * omega_rd != 0` obstructs free-floating uniform tension; radial boundary tethering (`38` tension-only cables: $\omega_{\text{rd}} = 1, \omega_{\text{cube}} = 1, \omega_{\text{oct}} = 2$) certifies exact zero interior force residual and exact Bunch–Kaufman Sylvester inertia `(14, 0, 0)` (`PASS`) vs. compression control `(0, 14, 0)` (`FAIL`).
>
> ### Verification Receipts
> - **4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `--standalone --json` bit-identical SHA-256 `5d10791e781301e1351ae909893880ad7da06187ac871d6308c1510205f70782` (`cmp -s` exact vs `maraldi_rd_exact_certificate.json`); `--check` `OK` (`payload_sha256=09be66213ef27efb...`, `certificate_sha256=3f79063decf03c8d...`); `test_maraldi_rd_exact_r5.py` `4/4 OK` (`0` skipped) in all 4 modes.
> - **Mutation & hygiene gates:** `aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`: **`49/49` (`100.0%`) KILLED** (`0` survived, `truncated=False`); exhaustive AST `BoolOp` sweep: **`10/10` (`100.0%`) KILLED**; `aletheia v2.0.0 audit-check studies/maraldi-rhombic-dodecahedron-exact --strict-ancestors --safety-scan PASS` (`4` files, `2/2` R4, `0` bare asserts/CRLF/leaks/pycache/safety; includes explicit `bit_length() <= 1329` cap and strict 64-lowercase-ASCII-hex digest check before `hmac.compare_digest`).
