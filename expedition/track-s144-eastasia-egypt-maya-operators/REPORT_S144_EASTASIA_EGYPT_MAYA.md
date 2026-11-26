# Track S144 (`EXP-Q35c` / `PREREG-W18`): Cross-Civilization Exact-$\mathbb{Z}/\mathbb{Q}$ Operators — East Asia, Ancient Egypt & Maya Dresden Multi-Clock

- **Preregistration Anchor:** `PREREG_W18_GLOBAL_CIVILIZATIONS_AND_NONPROSE_ENCODINGS.md` (`SHA-256 = 1440fa5fb2644b0d981fba866b8c6b8a471e6acea94046d4bff30635917d4a87`)
- **Schema:** `aletheia.s144.eastasia_egypt_maya_operators.v1`
- **Canonical Certificate:** `s144_eastasia_egypt_maya_certificate.json`
  - `payload_sha256 = 8c522d7a09eaf7d29899d87b2e28b54d73d7466ee12385e0386a5654c62796a3`
  - `certificate_sha256 = e5c3d119f42f26e48a07e4f6a4794d0d15905287e76b3564b7293bf5e0a2fdf2`
- **Arithmetic & Execution Regime:** Pure Python 3 stdlib (`int` + `fractions.Fraction`), **zero AST float literals**, **zero `math` imports**, **zero bare `assert`s**, CPU-only deterministic (`CUDA_VISIBLE_DEVICES=""`), zero laptop energy/power claims.

---

## 1. Epistemic Classification (`ALETHEIA` Law 4 — `N0` vs. `N1`)

To enforce strict `OWN_TERMS_FIRST` discipline and prevent anachronistic claims or language smuggling, every certified result is separated into two epistemic tiers:

1. **`N0` — Exact Classical Mathematical & Engineering Theorems (Self-Contained in $\mathbb{Z}/\mathbb{Q}$):**
   - `E1`: Exact fraction-free integer Gaussian elimination (`fangcheng`, *Jiǔzhāng Suànshù* Ch. 8, c. 200 BCE) on Problem 1 and signed-rod Problem 8 (`0` forward-elimination divisions, `0/1` residual).
   - `E2`: Exact non-coprime Chinese Remainder Theorem (*Dayan Qiuyi Shu*, Qin Jiushao 1247 CE) with fail-closed compatibility guard $a_i \equiv a_j \pmod{\gcd(m_i, m_j)}$, and exact Maya Dresden Codex calendar period identities ($260, 365, 584 \implies \mathrm{lcm} = 37{,}960$).
   - `E3`: Exhaustive rational optimality of Zu Chongzhi's $355/113$ (c. 480 CE) over all denominators $1 \le q \le 16{,}603$ ($p/q \ne 355/113$) anchored to al-Kāshī's exact rational $\pi$ bracket from `Foundation-0/bayt-al-hikma`.
   - `E4`: Exact bilinear Coulomb friction-hysteresis loop area (Green's theorem / Shoelace vs. closed form, `0/1` residual) and Jacobsen equivalent viscous damping ratio $\zeta_{\mathrm{eq}} = E_{\mathrm{diss}} / (4 \pi E_{\mathrm{elastic}})$ for nail-free *dougong* joints (*Yingzao Fashi*, 1103 CE).
   - `E5`: Exact unit-fraction verification of the canonical 19-entry Rhind Mathematical Papyrus (c. 1550 BCE) $2/n$ subset against greedy Fibonacci–Sylvester, including an explicit **Law-4 correction** on $2/n$ term counts and $2/13$.
   - `E6`: Exact 9-piece geometric dissection of Moscow Papyrus Problem 14 ($V = \frac{h}{3}(a^2+ab+b^2)$, `0/1` residual) and exact rational geometry of Great Pyramid *seked* $5.5 = 11/2$ palms per $7$-palm cubit (slope $14/11$, perimeter/height $44/7 = 2 \cdot \frac{22}{7}$, overturning margin $22/7\,g$).
2. **`N1` — Exact-$\mathbb{Q}$ Cross-Civilization & Modern Operator Unifications (Structural Isomorphisms, Not Historical Transmission Claims):**
   - **Multi-Clock Composite Phase-Locking (`E2` $\leftrightarrow$ `Foundation-0/fractals#56`):** Maya $(260, 365, 584)$ pairwise non-coprime clocks produce a `1,460×` reachable phase-space compression governed by Qin Jiushao's non-coprime CRT, structurally paralleling composite multi-clock finite-baseline phase separability.
   - **Rational $\pi$-Approximant Bridge (`E3` $\leftrightarrow$ `E6` $\leftrightarrow$ `Foundation-0/bayt-al-hikma`):** Al-Kāshī's 16-digit rational $\pi$ bracket certifies both Zu Chongzhi's `[3; 7, 15, 1, 292]` super-convergent ($4{,}740\times$ tighter than $22/7$) and the exact algebraic coincidence $44/7 = 2 \cdot (22/7)$ produced by *seked* $5.5$ (without claiming Khufu's builders intentionally encoded $\pi$).
   - **Three-Regime Passive Structural Dissipation Taxonomy (`E4` $\leftrightarrow$ `Track S142` $\leftrightarrow$ `Track S127`):** Unifies conservative elastic return (`alpha = 1`, $\Delta W_{\mathrm{cycle}} = 0/1$, matching `Track S127` `Rat NCAP` `elastic_dw_store = -3/4`, `elastic_dw_return = +3/4`), impulsive mortarless rocking restitution (`Track S142` Machu Picchu Housner block $b/h = 1/3 \implies r = 289/400$, $1-r = 111/400 = 27.75\%$), and continuous *dougong* friction-hysteresis ($\zeta_{\mathrm{eq}} \in [15\%, 30\%]$).

---

## 2. Certified Operator Summary (`E1`–`E6`, All `6/6 PASS`)

| Gate | Tradition & Operator | Certified Pure-$\mathbb{Z}/\mathbb{Q}$ Witnesses | Fail-Closed Controls | Status |
| :--- | :--- | :--- | :--- | :---: |
| **`E1`** | *Jiǔzhāng* Ch. 8 `fangcheng` (c. 200 BCE) | Pr. 1 Grain: `(37/4, 17/4, 11/4)`; Pr. 8 Signed Rods: `(1200/1, 500/1, 300/1)` (`has_neg_in=True`, `has_neg_mid=True`); `0` forward divisions, `0/1` residuals | Row-swap zero-pivot (`1` swap -> `(1/1, 2/1, 3/1)`); singular `[[1,2],[2,4]]` -> `SINGULAR_SYSTEM` | **PASS** |
| **`E2`** | Qin Jiushao *Dayan* CRT (1247 CE) + Maya Dresden | Sunzi `(3,5,7)->(23,105)`; Qin `(12,18,24,30)->(353,360)`; Granary `(83,110,135)->(24600,246510)`; Maya `lcm(260,365,584)=37960`, `2920=584×5=365×8`, `18980=260×73=365×52`, `1460×` compression, `(125,300,81)->12345` | Phase-forbidden Maya triple `(0, 1, 0)` mod `(260, 365, 584)` -> `INCOMPATIBLE_CONGRUENCES` | **PASS** |
| **`E3`** | Zu Chongzhi `355/113` (c. 480 CE) | Shared CF `[3, 7, 15, 1, 292]` on Al-Kāshī `[3.14159265358979323, 3.14159265358979326]`; strictly beats **all** `p/q != 355/113` for `1 <= q <= 16,603`; runner-up `51808/16491`; first beater `52163/16604`; `4,740×` better than `22/7`, `27×` better than Liu Hui `3927/1250`; Hurwitz `< 1/(292·113²)` | `max_q=16604` live-detects `52163/16604` beating `355/113`; bad CF/interval rejected | **PASS** |
| **`E4`** | *Dougong* Friction Hysteresis (*Yingzao Fashi*, 1103 CE) | Pure Coulomb `eta in {4/3, 3/2, 5/3}` -> `pi*zeta in {1/2, 2/3, 4/5}` (`15.92%`, `21.22%`, `25.46%`), hardened `alpha=1/10, eta=2` -> `9/11` (`26.04%`), all `0/1` shoelace residual & strictly in `[15%, 30%]`; `alpha=1` -> `0/1` (`Rat NCAP`); Housner `b/h=1/3` -> `r=289/400`, loss `111/400` (`27.75%`) | `u_m <= u_y` -> `NO_SLIP`; `alpha not in [0,1]` -> `BAD_ALPHA`; `b >= h` -> `NON_SLENDER_BLOCK` | **PASS** |
| **`E5`** | Rhind `2/n` Unit Fractions (c. 1550 BCE) | `19/19` exact `0/1` sums; **`14/19` Rhind max-denom wins** (`2/35`: `42` vs `630` = `15×`; `2/101`: `606` vs `5151` = `8.5×`), `4` ties (`5,7,11,23`), `1` honest loss (`2/13`: `104` vs `91`); general fractions `5/21` (`2` vs `3` terms, `14` vs `945`) & `4/17` (`3` vs `4` terms, `510` vs `3,039,345`) | Non-proper fraction -> `NOT_PROPER_FRAC`; non-increasing denoms -> `NON_INCREASING_DENOMS` | **PASS** |
| **`E6`** | Moscow Frustum (c. 1850 BCE) & *Seked* `5.5` | Pr. 14 `(h=6, a=4, b=2)`: `24 + 24 + 8 = 56/1` (`0/1` residual) + prism `45/1`, full pyramid `32/1`, rational `(9/2, 7/2, 3/2) -> 237/8`; Great Pyramid *seked* `11/2` -> slope `14/11`, `4B/H = 44/7 = 2·(22/7)`, overturning margin ladder `20/7 < 22/7 < 4/1` | `b < 0` or `b > a` -> `BAD_FRUSTUM_BASES` | **PASS** |

---

## 3. Law-4 Empirical Findings & Precision Corrections

1. **Rhind `2/n` Term-Count Lemma & `2/13` Honest Accounting (`E5`):**
   - **Proved Exact Lemma:** For every odd integer $n \ge 3$, the greedy Fibonacci–Sylvester algorithm on $2/n$ terminates in **exactly 2 terms**:
     $$\frac{2}{n} = \frac{1}{(n+1)/2} + \frac{1}{n(n+1)/2}.$$
     Consequently, **no** distinct unit-fraction expansion of $2/n$ (including `2/29` and `2/41`) can have strictly fewer terms than greedy (`rhind_fewer_terms_on_2_over_n_count = 0`). Instead, on `14 / 19` entries (`9, 15, 17, 19, 21, 25, 29, 31, 35, 37, 41, 43, 53, 101`), Ahmes traded extra terms (3–4 terms vs. 2) to dramatically slash the quadratic greedy max denominator $n(n+1)/2$ (e.g., `2/29`: `232` vs. `435`; `2/35`: `42` vs. `630`; `2/41`: `328` vs. `861`; `2/101`: `606` vs. `5151`).
   - **Honest Single Loss (`2/13`):** On `2/13`, the canonical Rhind expansion `1/8 + 1/52 + 1/104` has max denominator `104`, slightly exceeding greedy `1/7 + 1/91` (`91`). This reflects Ahmes's documented computational preference for even / $2$-smooth leading denominators (`8` rather than `7`) under Egyptian doubling/halving arithmetic.
   - **Non-Greedy Term-Count & Max-Denominator Dominance on General $a/b$ ($a \ge 3$):** Unlike $2/n$, general proper fractions exhibit simultaneous fewer-term AND smaller-denominator wins over greedy: `5/21 = 1/6 + 1/14` (`2` terms, max `14`) vs. greedy `(5, 27, 945)` (`3` terms, max `945`), and `4/17 = 1/5 + 1/30 + 1/510` (`3` terms, max `510`) vs. greedy `(5, 29, 1233, 3039345)` (`4` terms, max `3,039,345`, a `5,959.5×` blowup).
2. **Zu Chongzhi `355/113` Exact Sharp Optimality Boundary (`E3`):**
   - Exhaustive integer cross-multiplication over all $1 \le q \le 16{,}603$ (skipping only rational multiples $p/q = 355/113$ such as $710/226$) proves that `355/113` strictly beats every other rational fraction with denominator $< 16{,}604$.
   - The closest runner-up below the threshold is the semiconvergent `51808/16491` ($145 \cdot 355 + 333$ over $145 \cdot 113 + 106$), and the exact first rational with $q > 113$ that strictly beats `355/113` is the very next semiconvergent `52163/16604` ($146 \cdot 355 + 333$ over $146 \cdot 113 + 106$).

---

## 4. Verification Gates & Artifact SHA-256 Manifest

- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_s144_eastasia_egypt_maya.py --standalone`: bit-identical stdout SHA-256 `73e94f1377b250397cfde80f3224a97b53fb275154e161457149a35aa3c4f707` ×3.
  - `test_s144_eastasia_egypt_maya_r5.py`: **`9/9 OK ×3 -I`** (`0` AST floats, `0` `math` imports, `0` bare `assert`s).
- **`aletheia mutate --max-mutants 0 --add-cwd`:**
  - Default: **`72 / 72 = 100.0%`** (`survived = 0`, `truncated = False`).
  - `--guards require_ok`: **`72 / 72 = 100.0%`** (`survived = 0`, `truncated = False`).
- **Whole-File AST `BoolOp` Mutation Kill Rate:** **`16 / 16 = 100.0%`** (`0` survived).
- **Verified File SHA-256 Manifest (excluding this report, hashed post-write):**
  - `verify_s144_eastasia_egypt_maya.py`: `a5cad86e77705857cc89ca0098363acd3138b2ed7fcc7481c234cb7c47de769b`
  - `test_s144_eastasia_egypt_maya_r5.py`: `6ec77a31b1f8995e9848dcdb8ad3534fd6e90daca495f1a5882bdf264475f369`
  - `s144_eastasia_egypt_maya_certificate.json`: `73e94f1377b250397cfde80f3224a97b53fb275154e161457149a35aa3c4f707`
