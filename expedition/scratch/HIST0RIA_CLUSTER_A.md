# `hist0ria` Cluster A Excavation Report (Heritage & Lattice PRs)

**Scope:** Read-only excavation and independent verification of `Foundation-0/hist0ria` (PR `#1`), `Foundation-0/bayt-al-hikma` (PR `#27` vs open PR `#26`), and `Foundation-0/incentre-lattices` (PR `#114` vs open PR `#113`), plus Turn-0 domain-stripped portfolio interposition (`SOP-19`).

---

## 1. Repository & PR Ledger (SOP-9)

### 1.1 `Foundation-0/hist0ria` Full Inventory
- **Metadata:** `isPrivate: false`, `defaultBranchRef: main`, `licenseInfo: null`, `description: "excavations into historical science research"`.
- **Branches (`2` total):**
  - `main`: `9c189d9259373dc67401316b09a7061b53ce0f73` (1 file: `README.md`, 56 B, signed initial commit by `ahrazzle`).
  - `excavation/other-houses-and-transformed-fits`: `ca267752d1b448375509c510ddf649923c20533e` (5 commits ahead of `main`, authored/committed by `mithrax-exo`, commits 4–5 co-authored by Claude Fable 5.2).
- **Issues / Tags / PRs:** `0` issues, `0` tags, `1` PR total (PR `#1`, open draft). No `.github/workflows/` on `main` or PR `#1` (`statusCheckRollup: []`).

### 1.2 Target & Comparison PR Ledger

| Repo | `isPrivate` | PR# | State (Draft) | `headRefOid` | `mergeable` | CI Check-Runs | Files | `+ / -` | Author |
|---|---|---|---|---|---|---|---|---|---|
| `Foundation-0/hist0ria` | `false` | `#1` | `OPEN` (`true`) | `ca267752d1b448375509c510ddf649923c20533e` | `MERGEABLE` | None (`0/0`) | `17` | `+3948/-1` | `zero-aska` |
| `Foundation-0/bayt-al-hikma` | `false` | `#27` | `OPEN` (`true`) | `e9459d12da073830e622621541dfe7c2baa4ff2e` | `MERGEABLE` | `7/7 SUCCESS` | `6` | `+1629/-0` | `zero-aska` |
| `Foundation-0/bayt-al-hikma` | `false` | `#26` | `OPEN` (`false`) | `090f9112ac00f824748db9a65951a6fb17126e27` | `MERGEABLE` | `6/6 SUCCESS` | `26` | `+5478/-33` | `ahrazzle` |
| `Foundation-0/incentre-lattices` | `false` | `#114` | `OPEN` (`true`) | `0e425763bba6a72e7887dc264cf65d21863f38eb` | `MERGEABLE` | `3/3 SUCCESS`* | `4` | `+929/-0` | `zero-aska` |
| `Foundation-0/incentre-lattices` | `false` | `#113` | `OPEN` (`false`) | `e18db9dc6d9f52e5ef909ff4a7d132c79e08d3aa` | `MERGEABLE` | `3/3 SUCCESS`* | `18` | `+6766/-0` | `ahrazzle` |

\* **CI Coverage Caveat:** On `Foundation-0/incentre-lattices`, `.github/workflows/verify.yml` runs `make verify` (which executes `results/*` and `tools/*` only). It does **not** run `studies/` tests (`studies/nine-chapters-and-tangent-spheres/` in `#114`, or `studies/silver_polytope/` in `#113`). On `Foundation-0/bayt-al-hikma`, PR `#27` adds `.github/workflows/verify-kashi-polygon-acceleration.yml`, matching the 3-isolated-mode CI pattern of `verify-classical-exact-witnesses.yml` on `main`.

### 1.3 Complete File Lists of Target PRs

- **`Foundation-0/hist0ria#1` (17 files; 16 added, `README.md` modified):**
  - Root: `README.md` (`+63/-1`), `METHOD.md` (`+80`)
  - `atlas/`: `README.md` (`+50`), `houses.md` (`+102`), `operators.md` (`+201`), `records.md` (`+33`)
  - `excavations/other-houses/`: `README.md` (`+52`), `REPORT.md` (`+240`), `other_houses_certificate.json` (`+1`, payload SHA-256 `dab4cd2247b29c31d0f9ba2c5ada91d42de9fe2df74c0cf6d66f0841e9f820d3`, file SHA-256 `e14958f630f401cd971904e7ea9e754e77df4b22de3b733839f539bc4f9544c7`), `test_verify_other_houses.py` (`+226`), `verify_other_houses.py` (`+1123`)
  - `excavations/transformed-fits/`: `README.md` (`+46`), `REPORT.md` (`+167`), `run_law2b_gate.py` (`+44`), `test_verify_transformed_fits.py` (`+229`), `transformed_fits_certificate.json` (`+1`, payload SHA-256 `f34fc4b878e3cf13667a988f55308c914574e9f74fc9262424391e55db329557`, file SHA-256 `245b63ef57335978a946ac157ead809dd141e85fc4c3dca1fef8bfa24edcf662`), `verify_transformed_fits.py` (`+1290`)
- **`Foundation-0/bayt-al-hikma#27` (6 added files):**
  - `.github/workflows/verify-kashi-polygon-acceleration.yml` (`+43`)
  - `studies/kashi-polygon-acceleration/`: `README.md` (`+107`), `kashi_acceleration_certificate.json` (`+1`, payload SHA-256 `7d8198a39d74e048b174cd13e20a1aff9fa07aad9e344369e6fa953811b23bd2`, cert SHA-256 `161170ed0f9fb34eb73aa5ba1ef0abb444ebbca46805527cb72be8ff642e1e7f`, file SHA-256 `5a0d73afea7351fc69a4700e3de867da29a053d69c75e5138fe02e1e91933fe`), `kashi_acceleration_oracle.py` (`+648`), `test_kashi_acceleration_r5.py` (`+652`), `verify_kashi_acceleration.py` (`+178`)
- **`Foundation-0/incentre-lattices#114` (4 added files):**
  - `studies/nine-chapters-and-tangent-spheres/`: `README.md` (`+100`), `certificate.json` (`+1`, payload SHA-256 `48e74a3925a225e72efa73f56485d02d47c903a39291485e1bccb32505cd40f4`, file SHA-256 `f330784b130cda544ef83795e8b0fc7e1a6183fd1446ced03042c45dabc55de0`), `historical_checks.py` (`+608`), `test_historical_checks.py` (`+220`)

---

## 2. Core Mathematical, Historical & Formal Objects (Law 5 `OWN_TERMS_FIRST`)

Per Law 5, each tradition's native units, naming, and operational procedures are recorded before stripping to modern mathematical invariants. Every computed result across PR `#1`, `#27`, and `#114` is explicitly labelled **`N0`** (known, re-verified) and carries explicit provenance (`Computed`, `Source-checked`, `Recalled`, or `Reading`).

### 2.1 `Foundation-0/hist0ria#1`

1. **`METHOD.md` (Aletheia Adaptation for Transmitted Sources):**
   - 4-step workflow: (1) own terms + edition recorded -> (2) exact arithmetic (`int`, `Fraction`, whole-number intervals; zero floats; zero bare `assert`s; deterministic SHA-256 `--check`; must-fail controls) -> (3) Law 2b (`G0`–`G3`, `certify_transformational_steelman`) before accepting mismatch -> (4) typed bridge (`Same object`, `Instance`, `Same tool`, `Reading`, `Portal`).
   - Proposes a provisional reading of Aletheia's seven operator families for historical numbers: `T1_GAUGE_SIMILARITY` (rescaled constant/unit), `T2_AFFINE_BREGMAN` (tabulated offset), `T3_METRIC_CHART` (notation change, e.g., decimal written back as fraction), `T6_SUBSPACE_PROJECTION` (table partition), `T7_ORDER_DOMAIN_RESIDUAL` (order of operations / rounding rule); `T4`, `T5` unassigned.

2. **`excavations/other-houses/` (14 Exact Witnesses `W01`–`W14`):**
   - **W01 Hipparchus (via Plutarch):** Native question = number of compound propositions (*sumpeplegmena* / *axiōmata*) from 10 simple ones, negated and unnegated. Invariants: $103{,}049 = s_{10}$ (10th little Schröder number, verified 3 ways: recurrence, plane trees, Kirkman–Cayley 11-gon dissection face counts `[1,44,616,4004,14014,28028,32032,19448,4862]`); matches `math0/results/oeis-a281000` at $n=8$. Transmitted second number `310,952` vs `(s_10 + s_11)/2 = 310,954` (residual `2`).
   - **W02 Japanese Temple Geometry (*wasan* / *sangaku*, 1800 Tsuruoka; Mikami 1905):** Native statement = equal sum of inscribed-circle radii across triangulations of a cyclic polygon; incentres of cyclic quadrilateral form a rectangle (`8` cases). Invariants: boundary-cancellation formula verified across all triangulations of rational cyclic $4\dots 11$-gons (`4,862` triangulations at 11-gon, matching W01's associahedron vertices); negative control = sum of *squared* inradii (`3,480` distinct values at 11-gon).
   - **W03 *Nine Chapters* (*Jiuzhang suanshu* 9.16, *gougu* incircle):** Native rule = diameter $2ab/(a+b+c)$ (example legs $8, 15 \implies d=6$), Liu Hui form $a+b-c$. Invariants: equivalence across `315` primitive Pythagorean triples; on unit-half-side square ($s=2$, legs $\sqrt{2}$, hyp $2$) in $\mathbb{Q}(\sqrt{2})$, returns inradius $\sqrt{2}-1$ (`["-1","1"]`) and dot parameter $t^* = 2-\sqrt{2}$ (`["2","-1"]`) in `incentre-lattices/research/1-mechanics.md`.
   - **W04 Descartes (1643), Yamaji Nushizumi (1751), Irisawa Shintarō Hiroatsu (1822 Samukawa *sangaku*), Soddy (1936), Gosset (1937):** Native objects = curvatures (*kaku* / bends) of mutually touching circles/spheres and the 6-sphere necklace (*hexlet*). Invariants: quadratic form $\bigl(\sum b_i\bigr)^2 - n\sum b_i^2$ has congruence inertia $(n+1, 1, 0)$ for $n=2..8$; simplex hole equation $(n+1)(r+1)^2 = 2n$ ($n=2..12$); 6-step reflection chain matrix has finite order `6` in 3D (only `n in {2, 3}` yield integer step trace across $n=2..2000$; integer hexlet fixed `(-1,2,3)`, chain `[2,3,5,6,5,3]`); Apollonian packings up to curvature `100,000` across `8` roots reproduce Haag–Kertzer–Rickards–Stange (2024) missing quadratic families (`0/52` squares for `(-3,5,8,8)`, `0/111` $2n^2$ and `0/91` $3n^2$ for `(-4,5,20,21)`, etc.), cross-checked against a second independent enumerator up to `2,000`.
   - **W05 Liu Hui (263 CE) & Seki Takakazu (*Katsuyō sanpō*, 1712):** Native objects = Liu Hui polygon areas in circle of radius $10$ *cun* ($313\frac{584}{625}$ at 96-gon, $314\frac{64}{625}$ at 192-gon, adding $\frac{36}{625}$ vs $\frac{1}{3}\cdot\frac{105}{625}=\frac{35}{625}$ to state $\frac{3927}{1250}$); Seki's accelerated perimeter $b + (b-a)(c-b)/((b-a)-(c-b))$ on $2^{15}, 2^{16}, 2^{17}$-gons. Invariants (110-digit outward intervals): Seki's rule is exact on $s + c q^n$ (`16` kernel cases), agrees with one-third rule iff $q = 1/4$, cuts $2^{17}$-gon error from $(10^{-10}, 10^{-9})$ to $(10^{-19}, 10^{-18})$, and transferred to al-Kāshī's $3\cdot 2^{26,27,28}$-gons cuts error from $(10^{-18}, 10^{-17})$ to $(10^{-35}, 10^{-34})$ against $\pi$.
   - **W06 Dignāga (*Hetucakra*, ~500 CE):** Native 9-cell matrix of *hetu* presence (*all/none/some*) across *sapakṣa* (similar cases) and *vipakṣa* (dissimilar cases). Invariant: cells 2, 8 valid; 4, 6 contradictory; 1, 3, 5, 7, 9 inconclusive across all `155` example vectors $\le 6$ instances; structural reading of Aletheia Gates 3 & 6 (`NOT_SHOWN` at center).
   - **W07 Peirce (1880), Stamm (1911), Sheffer (1913), Post (1941):** Exhaustive clone closure over all `65,535` non-empty subsets of 2-input Boolean functions: `26` closed clones, `64,800` complete subsets, `2` sole-sufficient connectives (`NAND`, `NOR`); `4`-variable affine clone via binary Möbius degree $\le 1$ has `32` functions with weight enumerator `1 + 30 x^8 + x^16` — exact match to `cave-expedition` Bamana divination `RM(1,4)` (`bamana_rm14_codewords = 32`).
   - **W08 Babylonian Jupiter Tablets (350–50 BCE; Ossendrijver 2016) / Merton / Oresme:** Velocity trapezoid `[1/5, 19/120]` deg/day over `60` days = `43/4` deg (`10;45`); exact half-distance time `28;15,42,0,44,58` vs printed `28;15,42,0,48`.
   - **W09 Shen Kuo (*Mengxi bitan* ch. 18, 1088):** Go board `3^361` (173 decimal digits); `43` myriads (`10,000^43`) bounds `3^361`, while `52` overshoots by `35` orders of magnitude (see F3 correction).
   - **W10 Zhu Zaiyu (*Lülü jingyi*, 1595/96):** Exact `floor(10^24 * 2^(1/12)) = 1059463094359295264561825`, Pythagorean comma `531441/524288`, `7*53 = 371 < 372 = 31*12`; bridges to `continuum` Class A (`3^53 > 2^84`).
   - **W11 al-Khalīl ibn Aḥmad (8th c., via al-Suyūṭī):** Non-repeating `2..5`-letter permutations over 28 Arabic consonants: `756 + 19,656 + 491,400 + 11,793,600 = 12,305,412` (corrects garbled 3-letter transmitted term).
   - **W12 Sharaf al-Dīn al-Ṭūsī (d. ~1213):** Polynomial identity $4a^3/27 - x^2(a-x) = (x - 2a/3)^2(x + a/3)$ verified; discriminant signs match `48` cases.
   - **W13 Plato (*Republic* 509d–511e):** Divided line ratio $r/(1+r)^2$ middle-segment equality checked over `144` exact ratios.
   - **W14 Āryabhaṭa (*Āryabhaṭīya*, 499 CE):** Literal 24-sine difference rule with divisor `225` matches only `7` entries (`-63` at entry 24); best single integer divisor in `200..260` is `233` (`14` mismatches).

3. **`excavations/transformed-fits/` (8 Law 2b Cases `F1`–`F8`):**
   - **5 Gate-Certified Records (`CERTIFIED_TRANSFORMED_EXACT` at Aletheia `5fd1a24`):**
     - `F1_liu_hui_working_figures` (`T7_ORDER_DOMAIN_RESIDUAL`, `dof=2`, held-out constraints `3`, `0/12` null): keeping long leg to `1` decimal place below *hu* and truncating every remainder regenerates all 7 working figures (`12`..`96`-gon squared sides and quarters) uniquely out of 12 conventions; held-out test fixes rule on figure 1 and predicts the rest.
     - `F1_liu_hui_added_term` (`T3_METRIC_CHART`, `dof=0`, constraints `1`, `0/30` null): $(314\frac{64}{625} + \frac{35}{625}) = 314.1584 \to 314.16 = 314\frac{4}{25}$, and $314.16 - 314\frac{64}{625} = \frac{36}{625}$. (Note: `4/11` also hits `314.16` if denominator limit raised to 12; tested.)
     - `F2_aryabhata_table` (`T7_ORDER_DOMAIN_RESIDUAL`, `dof=2`, constraints `20`, `2/22` null): reading entries > 45° as versed sines ($R - \sin$) yields a single rounding threshold window $(0.7022, 0.7205)$ (contains `43/60`) explaining all `22` non-geometrically-fixed entries (20 forced leave-one-out).
     - `F2_aryabhata_rule` (`T1_GAUGE_SIMILARITY`, `dof=0`, `138` rational-rotation instances, `0/10` null): replacing `1/225` by $2(1 - \cos 3.75^\circ)$ (divisor in $(233;31, 233;32)$, matching Nīlakaṇṭha $233\frac{1}{2}$ / commentator $233;32$) makes the second-difference recurrence exact with conserved $s(n)^2 - s(n+1)s(n-1)$.
     - `F7_jupiter_crossing_time` (`T7_ORDER_DOMAIN_RESIDUAL`, `dof=0`, constraints `1`, `0/10` null): cutting crossing velocity at 5 sexagesimal places (`0;10,49,20,44,58`) reproduces Ossendrijver's printed `28;15,42,0,48`.
   - **4 Explicitly Not-Submitted Cases (`law2b_not_submitted`) + F8:**
     - `F3_shen_kuo_go_count`: collated Wikisource main text reads `43` (`52` is only a small-print variant note); `19`-point row `10^8` short = one dropped Chinese character ("one").
     - `F4_plutarch_second_number`: Netz scribal error (`4` misread as `two`) vs Acerbi-rejected no-bracket exclusion (`310,952`) — `1` datum cannot distinguish.
     - `F5_plimpton_322_slips` (**Recalled figures**): `5/6` mismatches are single-step slips (`1` wedge, square written, half written, `2` merged sexagesimal places); Row 2 diagonal (`3,12,1` vs `1,20,25`) unsolved.
     - `F6_jing_fang_53_steps` (**Recalled figure** `176,776` vs `176,777+frac`): `1/26` conventions (truncating in `27ths`) fits `1` number and predicts steps `29` (`90,816`), `52` (`132,582`), `56` (`104,756`), `57` (`139,675`) against *Hou Han shu*.
     - `F8_radius_ratio_lead_closed`: confirms $(n+1)(r+1)^2 = 2n$ matches `incentre-lattices/research/2-chemistry.md` (`0.1547`, `0.2247`, `0.2649`) and identifies cube (`n=4`) and checkerboard (`n=8`) hole-equals-ball thresholds.

4. **`atlas/` (Unverified `Recalled` Inventory):**
   - `operators.md` (15 cross-tradition operations), `houses.md` (16 centers + 50 scholars across Greek/Chinese/Korean/Japanese/Indian/Islamic/European/African/Pacific/Americas), `records.md` (17 historical empirical series), `README.md` (12 concrete starter tests).

---

### 2.2 `Foundation-0/bayt-al-hikma#27` (`studies/kashi-polygon-acceleration/`)
- **Own Terms First:** Jamshīd al-Kāshī (*al-Risāla al-Muḥīṭiyya*, 1424) computes $2\pi$ using inscribed/circumscribed regular $6\cdot 2^k$-gons ($k=0..27$, terminating at $3\cdot 2^{28} = 805{,}306{,}368$ sides) and states `6;16,59,28,1,34,51,46,14,50`. PR `#27` executes a strictly counterfactual numerical experiment applying Liu Hui's $c + (c-b)/3$ and Seki Takakazu's $\delta^2$ rule $b + (b-a)(c-b)/((b-a)-(c-b))$ to that polygon perimeter sequence, explicitly disclaiming historical knowledge or transmission.
- **Exact Operators & Invariants (`kashi_acceleration_oracle.py`):**
  - Pure-integer outward-rounded interval arithmetic at `SCALE = 10^110` (`math.isqrt` only, zero IEEE-754 floats, zero bare `assert`s, canonical ASCII JSON + `parse_float`/`parse_constant`/duplicate-key refusal).
  - Rationalized polygon recursion `side_sq = side_sq / (2 + sqrt(4 - side_sq))`, reference $2\pi$ via Machin (`32 arctan(1/5) - 8 arctan(1/239)` with `84` and `26` terms, width $< 10^{-100}$).
  - Headline error bounds against $2\pi$ (inscribed perimeters):
    - Raw $805{,}306{,}368$-gon ($k=27$): `1.59e-17` below (`16` dec / `9` sexag. places).
    - Liu Hui 1/3 rule ($k=26,27$): `4.85e-35` below (`34` dec / `19` sexag. places).
    - Seki $\delta^2$ rule ($k=25,26,27$): `1.94e-34` above (`33` dec / `18` sexag. places); ratio $(c-b)/(b-a) = 1/4$ to within `2.85e-18`.
    - Crossover: `k = 13` (`49,152` sides) beats raw $805{,}306{,}368$-gon (`3.49e-18` Liu Hui, `1.39e-17` Seki vs `1.59e-17`), while `k = 12` fails.
    - Input perturbation sensitivity ($\pm 10^{-40}$): at most `2x` amplification (Liu Hui) and `7x` amplification (Seki).
    - Exact `Fraction` identity checks (`20` limit cases + `45` rule-coincidence cases). Cross-checks all `27` polygons against `veins-and-branches/bayt_al_hikma_veins_certifier.py` within $10^{-18}$ and reproduces its 10-place sexagesimal bounds (`twopi_lo_sexagesimal_floor`, `twopi_hi_sexagesimal_ceil`), plus checks sine-series asymptotic error predictions $\pi^3/(3n^2)$, $\pi^5/(240n^4)$, $\pi^5/(960n^4)$ within $10^{-3}$.
- **Lean Hygiene:** `0` `.lean` files touched (no Lean formalisation). `aletheia mutate` reported `83/83` killed on oracle and `18/18` on CLI verifier in PR description.

---

### 2.3 `Foundation-0/incentre-lattices#114` (`studies/nine-chapters-and-tangent-spheres/`)
- **Own Terms First:**
  - *Part A:* *Nine Chapters* 9.16 (*gougu*, short legs $a=8$, $b=15$, hypotenuse $c=17$, inscribed diameter $d = 2ab/(a+b+c) = 6$, and Liu Hui form $a+b-c$). Applied to a triangle of the incentre drawing (square of side `2` centered at `0` with both diagonals, legs $\sqrt{2}$, hypotenuse `2`).
  - *Part B:* Descartes (1643) / Soddy (1936) / Gosset (1937) curvature relation $\bigl(\sum b_i\bigr)^2 = n\sum b_i^2$ for $n+2$ mutually touching balls in $\mathbb{R}^n$, specialized to $n+1$ unit balls + central hole ball of radius $r$: $(n+1)(r+1)^2 = 2n$.
- **Exact Operators & Invariants (`historical_checks.py`):**
  - Pure stdlib `int`, `Fraction`, exact $\mathbb{Q}(\sqrt{2})$ class `Qs2`, `isqrt`-based certified decimal brackets (`40` digits); zero floats, zero bare `assert`s.
  - Part A: verifies `2ab/(a+b+c) == a+b-c` on `315` primitive Pythagorean triples; computes exact barycentric incentre $t^* = 2 - \sqrt{2}$ (`["2","-1"]`), diameter $2\sqrt{2}-2$ (`["-2","2"]`), inradius $\sqrt{2}-1$ (`["-1","1"]`); checks equal distance $\sqrt{2}-1$ from base and all $2(n-1)$ facet-pyramid ridge walls for `n = 2..8`; confirms `hole = t* - r = r^2` so `hole/r = r = sqrt(2) - 1`; verifies exact strings in `research/1-mechanics.md` (`t* = 2 − √2`, `2R = 2√2 − 2`) and `research/2-chemistry.md` (`0.4142`).
  - Part B: verifies $(n+1)D^2 = 2n$ both from explicit $\mathbb{R}^{n+1}$ simplex coordinates and polynomial identity `tangent_relation_defect(n) == reduced_form(n)` for `n = 2..12`; matches `0.1547`, `0.2247`, `0.2649` in `research/2-chemistry.md` and `0.22474487`, `0.26491106` in `results/radius-ratio/certificate.json` within certificate tolerance `0.000001`; confirms $(r+1)^2 = 2 - 2/(n+1) < 2$ approaches $\sqrt{2}-1$ strictly from below, first printing `0.4142` at `n = 11124`; verifies cross-polytope `(hole/ball + 1)^2 == 2` for `n = 2..8`. Includes `11` `--corrupt` must-fail controls and tampered-note/certificate tests.
- **Lean Hygiene:** `0` `.lean` files touched (no Lean formalisation).

---

### 2.4 Independent Sandbox Verification Results (Read-Only)
All isolated Python checks below were executed locally against read-only PR snapshots and live `Foundation-0/*@main` reference files (`0` edits to repos):
- **`hist0ria#1` `other-houses`:** `verify_other_houses.py --check` (`-I -B`) -> `PASS OTHER_HOUSES witnesses=14 payload_sha256=dab4cd2247b29c31d0f9ba2c5ada91d42de9fe2df74c0cf6d66f0841e9f820d3`; `test_verify_other_houses.py` (`-I -B`) -> exit `0` (silent).
- **`hist0ria#1` `transformed-fits`:** `verify_transformed_fits.py --check` (`-I -B`) -> `PASS TRANSFORMED_FITS cases=8 payload_sha256=f34fc4b878e3cf13667a988f55308c914574e9f74fc9262424391e55db329557`; `test_verify_transformed_fits.py` under `-I -B`, `-I -O -B`, `-I -B -W error` -> exit `0` all 3 modes. (`run_law2b_gate.py` not executed; `aletheia` package not installed on this host.)
- **`bayt-al-hikma#27` (sandboxed with `veins-and-branches/*` from `@main`):** `test_kashi_acceleration_r5.py` and `verify_kashi_acceleration.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error` -> exit `0` all 3 modes, bit-identical `valid:true` JSON (`certificate_sha256: 161170ed...`).
- **`incentre-lattices#114` (sandboxed with `research/*` and `results/radius-ratio/certificate.json` from `@main`):** `test_historical_checks.py` and `historical_checks.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error` -> exit `0` all 3 modes, bit-identical `PASS HISTORICAL_CHECKS parts=2 payload_sha256=48e74a3925a225e72efa73f56485d02d47c903a39291485e1bccb32505cd40f4`.

---

## 3. Exact Conflict & Synergy Analysis vs PR `#26` and PR `#113`

### 3.1 `bayt-al-hikma#27` vs `bayt-al-hikma#26`
- **File & Merge Conflict Check:** **0 overlapping file paths.** PR `#27` adds 6 files solely in `.github/workflows/verify-kashi-polygon-acceleration.yml` and `studies/kashi-polygon-acceleration/`. PR `#26` modifies `README.md`, `verify_all_standalone.py` (60 -> 63 pinned files), `socratic-operator-seminar/` (6 files), and adds `VerifyAxioms.lean` to 3 existing Lean packages plus `studies/c1_c2_hurwitz_tusi/` (15 files). Neither edits `veins-and-branches/`, which PR `#27` cross-checks at runtime. PR `#27` deliberately leaves `verify_all_standalone.py` untouched (mirroring `studies/exact-classical-harmonic-optical-contraction-witnesses` already on `main`), avoiding any pinned-digest conflict with PR `#26`.
- **Lean & Formalization Contrast:** PR `#26` eliminates the last `2` `Classical.choice` axioms across all `1,137` compiled constants in `4/4` Lean packages and adds `107/107` literal-`[]` Lean `4.36.0` theorems (`IntRingNorm`, `C1Bridge`, `C2Bridge`, `BaytResonance`). PR `#27` has `0` Lean files and proves its identities (`20` limit cases + `45` coincidence cases) finitely.
- **Synergy:** PR `#26`'s Pure-`Init` `IntRingNorm` / `FieldQ` machinery can lift PR `#27`'s finite Seki/Liu Hui rational identities (`seki_rule_q(L - e, L - rho*e, L - rho^2*e) = L` and `liu_hui_rule_q(L - e, L - e/4) = L`) into universal `[]`-axiom Lean theorems, and `hist0ria#1` W12 (Sharaf al-Dīn al-Ṭūsī cubic factorization) directly complements `C2Bridge`/`heritage-exact-operators`.

### 3.2 `incentre-lattices#114` vs `incentre-lattices#113`
- **File & Merge Conflict Check:** **0 overlapping file paths.** PR `#114` adds 4 files solely in `studies/nine-chapters-and-tangent-spheres/`. PR `#113` adds 18 files solely in `studies/silver_polytope/`. Neither exists on `main` (`studies/` is newly created in both, with disjoint subfolders), and neither modifies `results/`, `certificates/`, `commitment/`, `research/`, `Makefile`, or `.github/workflows/`. Both merge cleanly in either order.
- **Deep Mathematical Synergy:** PR `#113`'s Pure-`Init` Lean `4.36.0` package (`studies/silver_polytope/lean/SilverPolytope/OrderedFieldQ2.lean` & `SilverFarkasPolytope.lean`, `212` theorems / `290` declarations, `0` `Classical.choice`, `0` `sorryAx`) already formalizes the **exact same `QSqrt2` objects** that PR `#114` computes in Python (`Qs2`):
  - `qsApexC` = `2 - sqrt(2)` (`t*` in PR `#114`, `drawing_dot_position_qs2 = ["2","-1"]`)
  - `qsSilverR` = `sqrt(2) - 1` (inradius in PR `#114`, `drawing_inscribed_radius_qs2 = ["-1","1"]`, cube limit)
  - `qsHalfStar` = `(sqrt(2) - 1)/2` (`CaB6` minimax optimum, matching PR `#113`'s `cab6_minimax_unique_qsqrt2` and `chebyshev_farkas_equilibrium_identity`).
  - **Steelman Opportunity:** PR `#114` currently has `0` Lean proofs ("elementary and are not proved here"). Importing PR `#113`'s `OrderedFieldQ2` and `FieldQ` immediately enables zero-Choice Lean proofs of both the Nine Chapters right-triangle identity (`2*leg*leg/(2*leg + hyp) = hyp - leg` giving `2*qsSilverR` and `1 - r = qsApexC`) and the universal tangent-sphere simplex reduction `(n+1)(r+1)^2 = 2n`.

---

## 4. Outbound Link Inventory (SOP-18)

### 4.1 Spawned Foundation-0 PRs & Internal Repo Links (from `hist0ria#1`, `#27`, `#114`)
- **Spawned Draft PRs listed in `hist0ria#1/README.md`:**
  - `https://github.com/Foundation-0/aletheia/pull/145` (domain pack for transmitted sources + Law 2b Liu Hui demo)
  - `https://github.com/Foundation-0/math0/pull/77` (Hipparchus 103,049 as Schröder instance)
  - `https://github.com/Foundation-0/incentre-lattices/pull/114` (Cluster A target)
  - `https://github.com/Foundation-0/cave-expedition/pull/38` (Post's affine class beside Bamana `RM(1,4)` in `symbiosis/historical-operators`)
  - `https://github.com/Foundation-0/bayt-al-hikma/pull/27` (Cluster A target)
- **Named Foundation-0 Internal Targets:**
  - `Foundation-0/aletheia`: `spec/LAWS_AND_GATES.md`, `spec/proposals/OWN_TERMS_FIRST.md`, `aletheia/gates_v2.py`, PR `141` (Bareiss certifier).
  - `Foundation-0/math0`: `results/oeis-a281000`.
  - `Foundation-0/incentre-lattices`: `research/1-mechanics.md`, `research/2-chemistry.md`, `results/radius-ratio/certificate.json`, `results/radius-ratio/PROOF.md`.
  - `Foundation-0/bayt-al-hikma`: `veins-and-branches/`, `heritage-exact-operators`, `arabic-lexicon`, `PREREGISTERED_HYPOTHESES.md`.
  - `Foundation-0/cave-expedition`: `symbiosis/historical-operators`.
  - `Foundation-0/continuum`: `thesis`, `packages/pi-packing-covering-dichotomy`, periodic table Class A (`3^53 > 2^84`, `SUBTRACTIVE_CANCELLATION_WALL`, `DIOPHANTINE_RESONANCE_LATTICE`).
  - Atlas portal targets: `astr0` (`plate-novae`), `ground0`, `fractals`, `cosmic-denoising`, `gfq-codes`, `quotient-lp-bounds`, `point-charges`, `relative-equilibria`, `ramanujan`, `silic0n`, `physics0`, `bi0`.

### 4.2 External Primary & Secondary URLs (Source-Checked in Reports)
- **Primary Texts:** Chinese Wikisource (`九章算術`, `九章算術_(四部叢刊本)/卷第一`, `夢溪筆談/卷18`, `律呂精義/內篇卷一`), Sanskrit Wikisource (`ARYABHATIYA_OF_ARYABHATA`) & Clark 1930 (Internet Archive), Arabic Wikisource (`al-Muzhir` `المزهر/النوع_الأول`), PerseusDL canonical GreekLit (`tlg0007.tlg112`, `tlg0007.tlg136`).
- **Literature & Reference Pages:** Stanley (1997, `hip.pdf`), Acerbi (2003, `acerbipub5.pdf`), Uegaki (2001, Mie Univ.), cut-the-knot (`CyclicQuadrilateral.shtml`), Osada (2009, RIMS `1625-19.pdf`), Haag–Kertzer–Rickards–Stange (2024, `arXiv:2307.02749`), Stocks (1911, Cambridge Core), Gupta (1972, IJHS), Yano (2019, HSSA), zbMATH (`1121604`, Hayashi 1997 review), Ossendrijver (2016, *Science*), Stephenson–Morrison–Hohenkerk (2016, PMC), Shara et al. (2017, `arXiv:1704.00086`), Bower et al. (2014, `arXiv:1403.0769`), Hogendijk (1989, doi `10.1016/0315-0860(89)90099-2`), `arXiv:2201.13282`, `scrollprize.org/grandprize`, Peirce & Jastrow (1885, York), IEP/SEP/Wikipedia background articles (Descartes, Soddy's hexlet, Liu Hui, Hetucakra, Sheffer, Post's lattice).

---

## 5. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Anomalies / Opportunities

Executed `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "hist0ria-cluster-A" --text "<domain-stripped primitives>" --json` and saved to `$HOME/Projects/expedition/scratch/HIST0RIA_INTERPOSE_A.json` (SHA-256 `72a732aa71d9a70e1f8b317fa557850f9fb90e24133bfa322e40f16b743216f2`).

### 5.1 Pillar Matrix (`6/7` Pillars Hit)

| Score | Pillar | Matched Primitives | Top Surfaced Archive Nodes |
|---:|---|---|---|
| `6` | `optimization_quantization` (`SiliQuant` / `Weft`) | `convex_covering_packing` (`lattice`, `packing`), `minimax_lp_chebyshev` (`chebyshev`, `polytope`), `asymptotic_crossover_finite_regime` (`finite-precision`, `fixed-radix`) | `track-s77-mellin-glu-wsp-quantization-tomography`, `track-s31-aletheia-v22-society-misfolding-tomography`, `track-s67-blockh4-and-reentrant-flip-ceer`, `track-s175d-1p5b-lora-es-s1` |
| `4` | `pure_math_formal` (`math0` / `quotient-lp-bounds` / `point-charges` / `incentre-lattices`) | `combinatorial_matroid_polytope` (`cross-polytope`, `simplex`), `riemannian_sectional_curvature` (`interval arithmetic`), `spectral_inertia_duality` (`inertia`) | `track-s204-gemma4-farkas`, `track-s21h-point-charges-lean-compiler`, `track-s21d-point-charges-n7-n8-frontier`, `track-s105-dual-chow-matroid-tomography` |
| `4` | `verification_swarm` (`Aletheia` / `CS-01..CS-28`) | `eval_governance_efficiency` (`audit`, `fail-closed`, `verifier`), `asymptotic_mirage_mutation_gate` (`finite-precision`) | `track-s160-wave21-exact-operators`, `track-s168-aletheia-velocity-engine`, `track-s201-research-dag`, `track-s147-continuum-universal-invariants` |
| `2` | `historical_heritage` (`Bayt al-Hikma` / `SOP-16`) | `classical_exact_operators` (`fixed-radix`, `recurrence`) | `track-s164-fourier-mux-holosphere-v5`, `track-s138-heritage-fractals-interposition`, `repo:Foundation-0/bayt-al-hikma`, `portal:P193` |
| `1` | `architecture_silicon` (`HoloSphere` / `HoloEmit`) | `recurrent_loop_state_transport` (`recurrence`) | `track-s164-fourier-mux-holosphere-v5`, `track-s126-holoemit-lean436-ptx-avx512`, `track-s189-silisphere-v5`, `track-s156b-bias-monarch2-fwht-head` |
| `1` | `physical_engineering` (`OptiFab` / `Point-Charges`) | `physical_mechanics_field` (`structural`) | `track-s21h-point-charges-lean-compiler`, `track-s21d-point-charges-n7-n8-frontier`, `track-s20a-point-charges-n2-equilibria`, `track-s37-entropy-smoothing-bulk-projection` |
| `0` | `bio_connectome` (`MaleCNS` / `S20c`) | None (`CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE`) | — (confirmed N/A for Cluster A computed studies; physiological mentions exist only in unverified `atlas/`) |

### 5.2 Top `epistemic_rag.sqlite` Direct Hits (`8/8` `EXACT_OPERATOR_VERIFIED`)
1. `repo:siliconcordat/weft` (`rrf=113/609`, `ppr=6043/500000`)
2. `repo:Moissanite-Labs/silitok` (`rrf=59/330`, `ppr=5713/1000000`)
3. `track:track-s119-barrington-su2-dag-compiler` (`rrf=31/184`, `ppr=487/100000`)
4. `repo:Foundation-0/ramanujan` (`rrf=4/33`, `ppr=279/62500`)
5. `repo:Foundation-0/cave-expedition` (`rrf=4/35`, `ppr=1853/500000`)
6. `repo:Foundation-0/hawking` (`rrf=1/9`, `ppr=3537/1000000`)
7. `repo:Foundation-0/quantum` (`rrf=4/39`, `ppr=1533/500000`)
8. `track:track-s85-mesh-transformations-unlock` (`rrf=4/41`, `ppr=2767/1000000`)

### 5.3 Concrete Cross-Pollination Opportunities & Observed Anomalies / Gaps
- **Cross-Pollination Opportunities:**
  1. **SiliQuant / Weft (`optimization_quantization`):** PR `#27`'s fixed-precision sensitivity amplification bounds (`2x` Liu Hui, `7x` Seki) and `atlas/operators.md` Test 7 (Takebe repeated extrapolation hitting finite-radix precision floor = `SUBTRACTIVE_CANCELLATION_WALL`) directly model fixed-radix convergence ceilings alongside `incentre#113` Chebyshev minimax & `SiliQuant` lattice shaping.
  2. **Pure-`Init` Lean `4.36.0` Elevations:** Formalize `#114` Nine Chapters / Descartes-Soddy inside `#113`'s `SilverPolytope/OrderedFieldQ2.lean`; formalize `#27` Seki/Liu Hui rational identities and `hist0ria#1` W12 Sharaf al-Dīn cubic factorization inside `#26`'s `IntRingNorm`/`FieldQ`.
  3. **Bareiss Sylvester-Inertia & Niven Holonomy:** `hist0ria#1` W04 proves Lorentzian `(n+1, 1, 0)` congruence inertia for Descartes-Soddy forms (`n=2..8`) and 6-step finite-order hexlet rotation (`cos θ = 1/(n-1)`, order 6 iff `n=3` via Niven's criterion), bridging `point-charges` (`S21d`), `pi-packing-covering-dichotomy`, and `bayt#26` `C1Bridge`/`C2Bridge`.
  4. **Pre-Registered Arabic Lexicon Test (`atlas` Test 1):** al-Khalīl's 8th-century phonetic classes (`W11`) supply a tradition-native pre-registered partition for Greenberg root-consonant avoidance in `bayt-al-hikma/arabic-lexicon`.
- **Anomalies & Gaps Observed:**
  1. **CI Blind Spot on `incentre-lattices#114`:** GitHub Actions `make verify` is green (`3/3`), but `Makefile` never invokes `studies/`, leaving PR `#114` unexecuted in CI (unlike `bayt-al-hikma#27`, which added its own workflow). `hist0ria#1` has `0` CI workflows.
  2. **Recalled Figures & Missing Literature in `hist0ria#1`:** `F5` (Plimpton 322) and `F6` (Jing Fang) rely on unverified recalled numbers (`TRANSMITTED_FIGURES`), and Hayashi (1997) was not obtained for `F2` (Āryabhaṭa); if Hayashi regenerates all 24 entries, the `0.7022..0.7205` threshold account is superseded. Moreover, `F2_aryabhata_rule` lists `138` "held-out constraints" that are synthetic identity check points rather than empirical historical data (self-disclosed under `Limits`).
  3. **Zero Human Review / Zero Lean / Partial Mutation:** All 3 PRs (`#1`, `#27`, `#114`) are `isDraft: true` with `0` human reviews and `0` Lean proofs; only `bayt-al-hikma#27` reports `aletheia mutate` (`83/83` + `18/18`).
  4. **Value of Source-Checking Caught Prior Recalled Drift:** `other-houses` W09 initially echoed `52` myriads for Shen Kuo from old/memory readings, which `transformed-fits` F3 corrected upon reading collated Wikisource (`43` in main text; `52` only in small-print variant note).
  5. **Host Environment Note:** `run_law2b_gate.py` in `hist0ria#1` could not be re-run locally because `aletheia` is not installed on this host (not a defect of the PR; PR records Aletheia `5fd1a24` pass).
