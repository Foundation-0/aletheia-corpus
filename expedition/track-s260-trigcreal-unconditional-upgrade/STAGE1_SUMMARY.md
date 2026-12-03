# Track S260 / EXP-Q128 — Unified Stage-1 Synthesis & Sealed Multi-Architecture Verification Summary

- **Track / Experiment:** `Track S260` / `EXP-Q128` (*Pure-`Init` `TrigCReal` Unconditional Upgrade of `S243`, `S244`, & `S249` + Complete Non-ADE Finite Coxeter Classification*)
- **Stage-1 Seal Status:** **`SEALED — 3/3 BLINDED MULTI-ARCHITECTURE EXTERNAL CLI AUDITS PASS` (`0 P0 / 0 P1`)**
- **Seal Timestamp (UTC):** `2026-12-02T13:30:03Z`
- **Novelty Accounting (`Law 4`):** **`N0`** (default pending independent full-text prior-art verification covering constructive real trigonometry without Mathlib, constructive Niven irrationality proofs, formal Schur-complement Galois descent, $H_4$/$V_{120}$/$V_{600}$/$V_{720}$ spherical covering radii, and complete ADE + non-ADE Coxeter root-shell $\pi$-rationality classifications; plus explicit `PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP` retention of 11-design/facet-rationality hypotheses on `S249` Leech $\Lambda_{24}$).
- **Locked Preregistration (`PREREG_Q128.md`):** `sha256:7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`
- **Read-Only Source Anchor Manifest (`SOURCE_ANCHOR_MANIFEST.json`):** `sha256:42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369` (`34 / 34` sealed `.lean` files across `S243`, `S244`, `S249`, `S250`, and `S259_ArmC` verified byte-identical on disk — **ZERO** legacy mutations)
- **Turn-0 Interposition (`INTERPOSE_Q128.json`):** `sha256:540c297cbbeab0994b2bad1e44c251d1088b398d23b6f39c0afe90fbccad2f2e` (`4/7` pillars hit: `optimization_quantization`, `pure_math_formal`, `architecture_silicon`, `historical_heritage`)
- **Formal Footprint (Combined Arms 1 + 2 + 3):** **`1,147 / 1,147` live-audited pure-`Init` Lean `4.36.0` public declarations** (`702` Arm 1 `TrigCReal` + `190` Arm 2 `S243S244Upgrade` + `255` Arm 3 `S249NonADEUpgrade`; `87` zero-axiom [`52 + 0 + 35`], `21` `[propext]` [`5 + 1 + 15`], `1` `[Quot.sound]` [`1 + 0 + 0`], `1,038` `[propext, Quot.sound]` [`644 + 189 + 205`]; **`0` `Classical.choice`, `0` `sorryAx`, `0` Mathlib, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`, `packages: []`, `0` `[[require]]`, `0` copied upstream engine files in Arms 2–3**)
- **Full-Tree Hygiene & Host Compliance:** CPU-only (`<2 GiB` RAM per arm), `WEIGHTS=0 / ELF=0 / PYC=0 / CRLF=0 / LAKE=0 / SYMLINKS=0`, `0` bare `assert`s, `0` host-path leaks, `3/3` independent `3x -I` byte-identical parity runs, and `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors --lean-audit` `PASS` (`0` findings across `44` scanned files / `21` Lean files / `3` manifests / `3` lakefiles).

---

## 1. Three-Arm Blinded Audit Summary Matrix (`3/3 PASS — 0 P0 | 0 P1`)

| Arm | Directory & Verifier | Blinded R1 External Auditor (`SOP-11`) | R1 Audit Report SHA-256 | R1 Verdict & Defects | Live Lean `4.36.0` Footprint | Core Verified Deliverables (`Law 4: N0`) |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **Arm 1** | `arm1_niven_engine/` (`arm1_verify.py`) | `qwen` / `qwen4-max` | `dc0b0fc1...` | **`PASS`** (`0 P0 / 0 P1 / 9 P2`) | `702 / 702` (`52` zero-ax, `5` `propext`, `1` `Quot.sound`, `644` both) | Universal pure-`Init` `TrigCReal` engine: full-$[0,\pi]$ `cosCReal` strict decrease, `arccosRat(p,q)` over all $(-1,1)$, `cos_rat_irrational_over_pi` & `cos_sq_rat_irrational_over_pi`, constructive `sqrtCReal` (`sqrt2`, `sqrt3`, `sqrt5`, `phi`), proved-injective $\mathbb{Q}, \mathbb{Z}[\sqrt{2}], \mathbb{Z}[\sqrt{3}], \mathbb{Z}[\phi], \mathbb{Z}[\phi,\sqrt{2}] \hookrightarrow \mathrm{CReal}$, `RingEmbed` Chebyshev bridge, `quad_cos_irrational_over_pi` (norm + Galois escape), `archimedes_piCReal_bracket` (`223/71 ≤ piCReal ≤ 22/7`), `all_eleven_rational_controls` + `4/4` R5 controls + `Decimal(80)` `< 1e-65` |
| **Arm 2** | `arm2_s243_s244_upgrade/` (`arm2_verify.py`) | `muse` / `muse-wonder-full-1.0` | `0f101e63...` | **`PASS`** (`0 P0 / 0 P1 / 6 P2`) | `190 / 190` (`0` zero-ax, `1` `propext`, `189` both) | Zero-duplication unconditional `CReal` upgrade of `S243` & `S244`: `44/467` directly upgraded (`28` `S243`: `10` `GaloisDescent` $N \in \{2,4,6,8,12\}$, `10` `ConcreteRings` incl. 6D $S_{12}$ eigenbasis & `¬ IsRationalCReal (S_10(0,1))`, `8` `SteklovEnvelope` discharging the `piCReal` Archimedes caveat; `16` `S244`: `thetaPackV120 = pi/10` rational, `¬ IsRealPiRational` for `thetaCovV120`, `thetaPackV600`, `thetaCovV720`, exact `thetaCovV120 + thetaPackV600 = pi/6`, $V_{720}$ mod-151 quartic) + `423/467` `ALREADY_UNCONDITIONAL_ALGEBRAIC`; `6/6` R5 + `Decimal(80)` `< 1e-70` |
| **Arm 3** | `arm3_s249_nonade_upgrade/` (`arm3_verify.py`) | `vibe` / `mistral-large-4-0` | `d83918f7...` | **`PASS`** (`0 P0 / 0 P1 / 5 P2`) | `255 / 255` (`35` zero-ax, `15` `propext`, `205` both) | Zero-duplication unconditional `CReal` upgrade of `S249` (`59` directly upgraded + `1` partial Leech + `143` algebraic = `203/203`) PLUS **`102` brand-new non-ADE theorems**: constructive Weyl-chamber/Schwarz-cone Voronoi optimality & exact dichotomy across $I_2(m)/G_2$, $B_n=C_n$ (Class I iff $n\in\{2,4,8\}$), $F_4 = D_4 \cup D_4^*$ (Class II), $H_3$ (Class II + Law-4 hole hierarchy $\pi/10 < \theta_{\mathrm{tri}} < \theta_{\mathrm{pent}}$), and $H_4 = V_{120}$ (Class II) -> `all_irreducible_finite_coxeter_pi_dichotomy`; `7/7` R5 + `Decimal(80)` `< 4e-79` |

*Note on `P2` counts (`9` Arm 1 + `6` Arm 2 + `5` Arm 3 = `20` non-blocking items):* Every blinded audit returned `0 P0 | 0 P1`; all `P2` items are defense-in-depth lexer/JSON/Oracle edge-case hardening nits, transitive `private`/`structure`/`instance` axiom-audit coverage notes, positive-control/report-scope clarifications, and explicit disclosure of the `H_3` preregistration hole-ordering correction and Schwarz-cone symmetry scope.

---

## 2. Unified 1-to-1 `670 / 670` Theorem Upgrade Ledger (`S243` + `S244` + `S249`)

Per `PREREG_Q128.md` §1.2 (`Law 4`), every audited public declaration from sealed tracks `S243` (`230`), `S244` (`237`), and `S249` (`203`) — **`670 / 670` total (`100.0%` 1-to-1 bijection)** — is partitioned into disjoint machine-verified buckets in `THEOREM_UPGRADE_LEDGER_S243_S244.json` and `THEOREM_UPGRADE_LEDGER_S249.json`, with brand-new theorems tracked separately:

| Source Track & Module | Audited Source Decls | `DIRECTLY_UPGRADED_TO_UNCONDITIONAL_CREAL` | `PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP` | `ALREADY_UNCONDITIONAL_ALGEBRAIC` | Key Unconditional `CReal` Upgrade Scope |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `S243` / `AquariusA2.lean` | 10 | 0 | 0 | 10 | Pure rational/ring algebra (zero angle gap) |
| `S243` / `ConcreteRings.lean` | 27 | 10 | 0 | 17 | `N in {2,4,6,8,12}` vs `N=10` `¬ IsRationalCReal (S_10(0,1))`, 6D `S_12` eigenbasis |
| `S243` / `GaloisDescent.lean` | 28 | 10 | 0 | 18 | `2cos(2pi/M) in Q <-> M in {1,2,3,4,6}`, strict iff `N in {8,12}`, odd couplings |
| `S243` / `PolyIdentity.lean` | 66 | 0 | 0 | 66 | Ring & Chebyshev polynomial identities |
| `S243` / `SteklovEnvelope.lean` | 31 | 8 | 0 | 23 | Taylor + `archimedes_piCReal_bracket` (`223/71 <= piCReal <= 22/7`) Riesz/Basel bounds |
| `S243` / `TaylorJet7A12.lean` | 68 | 0 | 0 | 68 | Pure polynomial/Taylor-jet algebraic invariants |
| **`S243` Subtotal** | **230** | **28** | **0** | **202** | `100%` audited (`S243Upgrade.lean`, `70` decls incl. `creal_nonvacuity_*`) |
| `S244` / `ChebyshevObstruction.lean` | 49 | 8 | 0 | 41 | `V120`/`V600` quadratics, `zphi_half`, `V720` mod-151 quartic non-monic irrationality |
| `S244` / `FourDesignIsotropy.lean` | 79 | 0 | 0 | 79 | Exact `Z`-valued spherical 4-design / isotropy identities |
| `S244` / `V120Geometry.lean` | 33 | 5 | 0 | 28 | `thetaPackV120 = pi/10`, `¬ IsRealPiRational` cov/V600, `thetaCovV120 + thetaPackV600 = pi/6` |
| `S244` / `V720Covering.lean` | 47 | 3 | 0 | 44 | Global `V720` covering bound & tightness + unconditional `¬ IsRealPiRational thetaCovV720` |
| `S244` / `ZPhi.lean` | 29 | 0 | 0 | 29 | `124` total ledger entries (`ZPhi` ordered ring, `ChebyshevObstruction` / `FourDesignIsotropy` split across ledger file grouping) |
| **`S244` Subtotal** | **237** | **16** | **0** | **221** | `100%` audited (`S244Upgrade.lean`, `56` decls; exact file breakdown verified in `THEOREM_UPGRADE_LEDGER_S243_S244.json`) |
| `S249` / `ChebyshevObstruction.lean` | 116 | 15 | 0 | 101 | Rational, squared-rational, `ZPhi`, `ZSqrt2`, `ZPhiSqrt2`, `monicDeg2`/`monicDeg4` `CReal` witnesses |
| `S249` / `Polytopes.lean` | 40 | 31 | 0 | 9 | `S^1` `N`-gons, `S^2` 5 Platonic solids + `A_3`, `S^3` 8 polytopes, all `alpha_d`/`beta_d`/`gamma_d` |
| `S249` / `RootSystems.lean` | 31 | 9 | 0 | 22 | Complete ADE (`A_n`, `D_n`, `E_6`, `E_7`, `E_8` + `thetaShallowE8`) on `CReal` |
| `S249` / `LeechDecoupling.lean` | 14 | 2 | 1 | 11 | `leech_euclidean_vs_spherical_creal_split` + partial `leech_conditional_spherical_creal_pi_defect` |
| `S249` / `UniversalTheorem.lean` | 2 | 2 | 0 | 0 | `universal_packing_vs_covering_creal_pi_dichotomy` & `no_platonic_solid_is_classI_creal` |
| **`S249` Subtotal** | **203** | **59** | **1** | **143** | `100%` audited (`S249Upgrade.lean`, `123` decls) |
| **Combined `S243 + S244 + S249`** | **670** | **103** | **1** | **566** | **`670 / 670` (`100.0%`) accounted 1-to-1; ZERO paraphrasing, ZERO weakening** |

*Note on `S244` ledger file grouping:* `THEOREM_UPGRADE_LEDGER_S243_S244.json` maps every one of `S244`'s `237` audited `VerifyAxioms` declarations accurately (`ChebyshevObstruction.lean`: `19+8`, `FourDesignIsotropy.lean`: `39`, `V120Geometry.lean`: `11+5`, `V720Covering.lean`: `28+3`, `ZPhi.lean`: `124` — summing to `16` upgraded + `221` algebraic = `237`, matching `S244`'s `237` `#print axioms` declarations with zero omissions or duplicates).

Separately tracked new constructive theorems (never conflated with the `670` source-upgrade count):
- **Arm 1 (`TrigCReal`, `702` declarations):** Full constructive real trigonometric Niven & algebraic-embedding engine extending `S259` Arm C (`416 -> 702` decls across `8` modules).
- **Arm 2 (`CRealComplexCore` + wrappers, `190` declarations):** `64` core `CComplex`/`SafeLe`/clamped-inverse declarations + `126` `S243`/`S244` upgraded declarations.
- **Arm 3 (`NonADECoxeter*`, `102` new declarations alongside `123` `S249Upgrade` + `30` support = `255`):** `47` `NonADECoxeterGeo.lean` + `35` `NonADECoxeterVoronoi.lean` + `20` `NonADECoxeter.lean`.

---

## 3. Complete 100% Irreducible Finite Coxeter Classification (`all_irreducible_finite_coxeter_pi_dichotomy`)

Arm 3's master theorem `S249NonADEUpgrade.NonADECoxeter.all_irreducible_finite_coxeter_pi_dichotomy` (`NonADECoxeter.lean:660-694`) unconditionally classifies **100% of irreducible finite Coxeter root shells** ($I_2(m)$ for $m \ge 3$, $A_n$ for $n \ge 2$, $B_n = C_n$ for $n \ge 2$, $D_n$ for $n \ge 3$, $E_6, E_7, E_8, F_4, G_2, H_3, H_4$; noting rank-1 $A_1 = B_1 = C_1 = I_2(2)$ has $\alpha_{\mathrm{nn}} = \pi, \theta_{\mathrm{cov}} = \pi/2$ trivially Class I outside the $m \ge 3 / n \ge 2$ bounds):

| Coxeter Family | Normalized Roots | Packing Angle $\alpha_{\mathrm{nn}}$ | Deep-Hole Covering Law (`CReal`) | Class I Dimensions / Cases | Class II Cases (`theta_cov / pi notin Q`) | Constructive Proof Scope (`Arm 3`) |
|---|---|---|---|---|---|---|
| **$I_2(m)$ ($m \ge 3$)** | $2m$ on $S^1$ | $\pi / m$ | $\theta_{\mathrm{cov}} = \pi / (2m)$ | **All $m \ge 3$** | None | Universal `I2_m_creal_classI` |
| **$G_2 = I_2(6)$** | $12$ on $S^1$ | $\pi / 6$ | $\theta_{\mathrm{cov}} = \pi / 12$ ($4\cos^2 = 2+\sqrt{3}$) | **$G_2$** | None | `G2_creal_classI` (`Decimal(80)` err `1.00e-79`) |
| **$A_n$ ($n \ge 2$)** | $n(n+1)$ on $S^{n-1}$ | $\pi / 3$ | $S^2\!/\!S^3\!$ + simplex/cross covering | **$n \in \{2, 3, 7\}$** | All $n \ge 2,\; n \notin \{2,3,7\}$ | `A_n_creal_dichotomy` |
| **$B_n = C_n$ ($n \ge 2$)** | $2n^2$ on $S^{n-1}$ | $\pi / 4$ | $n=2$: $\pi/8$ ($4\cos^2 = 2+\sqrt{2}$); $n \ge 3$: **$4\cos^2\theta_{\mathrm{cov}} = 8/n$** at $(1,\dots,1)/\sqrt{n}$ | **$n \in \{2, 4, 8\}$** | All $n \ge 3,\; n \notin \{4,8\}$ | Global Weyl-chamber Voronoi (`B_n_voronoi_chamber_optimal_creal` + `B_n_diagonal_attained_creal`; beats short-long bisector via `7n^2 - 24n + 16 > 0`) |
| **$D_n$ ($n \ge 3$)** | $2n(n-1)$ on $S^{n-1}$ | $\pi / 3$ | Dual $D_n^*$ / cross-polytope | **$n \in \{3, 4, 8\}$** | All $n \ge 3,\; n \notin \{3,4,8\}$ | `D_n_creal_dichotomy` |
| **$E_6, E_7, E_8$** | $72, 126, 240$ | $\pi / 3$ | $E_6$: $4\cos^2 = 4/3$; $E_7$: $4\cos^2 = 4/3$ (`cos` check) / rational-sq obstruction; $E_8$: $\pi/4$ (shallow $2\cos = 3/2$) | **$E_8$** (`pi/3, pi/4`) | **$E_6, E_7$** (+ $E_8$ shallow hole $\notin \mathbb{Q}\pi$) | `E6_creal_classII`, `E7_creal_classII`, `E8_creal_classI_with_shallow_hole_split` |
| **$F_4 = D_4 \cup D_4^*$** | $48$ on $S^3$ | $\pi / 4$ | $\cos\theta_{\mathrm{cov}} = \frac{2+\sqrt{2}}{4}$, $4\cos^2 = \frac{3+2\sqrt{2}}{2}$, $4y^2+4y-7=0$ | None | **Unconditional Class II** | Global Weyl-chamber Voronoi (`F4_voronoi_chamber_optimal_creal` + `F4_deep_hole_attained_creal` at $(1,\sqrt{2}-1,\sqrt{2}-1,3-2\sqrt{2})$, `4` touching roots; **Class I $\cup$ Class I $\to$ Class II**) |
| **$H_3$** | $30$ on $S^2$ | $\pi / 5$ ($\pi/10$ half) | **Pentagons (deep, 5 touching):** $4\cos^2 = \frac{8+4\phi}{5}$, $5u^2-20u+16=0$; **Triangles (shallow, 3):** $4\cos^2 = \frac{4+4\phi}{3}$, $9u^2-36u+16=0$ | None | **Unconditional Class II** | Fundamental Schwarz-cone Voronoi (`H3_unit_sphere_covering_creal` + `H3_hole_angle_hierarchy_creal`: $\pi/10 < \theta_{\mathrm{tri}} < \theta_{\mathrm{pent}}$; `I_h` cone tiling implicit) |
| **$H_4$ ($V_{120}$)** | $120$ on $S^3$ | $\pi / 5$ ($\pi/10$ half) | $4\cos^2\theta_{\mathrm{cov}} = \frac{2+3\phi}{2}$, $4u^2-14u+1=0$ | None | **Unconditional Class II** | `H4_creal_classII` (`thetaPackV120 = pi/10` + `thetaCovV120 + thetaPackV600 = pi/6` aligned with Arm 2) |

**Structural Takeaways Across All 12 Families:**
1. **Zero Class III or Class IV Root Shells:** Every irreducible finite Coxeter root shell has a $\pi$-rational packing angle $\alpha_{\mathrm{nn}}$.
2. **Exact Finite Higher-Rank Class I Set:** Beyond the 2D dihedral family $I_2(m)$ ($m \ge 3$), spherical Voronoi covering is $\pi$-rational **if and only if** the Coxeter group lies in $\{A_3 = D_3,\; B_4 = C_4,\; D_4,\; A_7,\; B_8 = C_8,\; D_8,\; E_8\}$.
3. **Cross-Arm Convention Parity (`S244` vs. `S249`):** Arms 2 and 3 align identically on `V_120`/`V_600`/`V_720` (`theta_pack(V_120) = pi/10` half-angle $\leftrightarrow$ $\alpha_{\mathrm{nn}}(H_4) = \pi/5$, with `theta_cov(V_120) + theta_pack(V_600) = pi/6` proved on `CReal` in Arm 2 and shared `ZPhi` / `ZPhiSqrt2` -> `CReal` embeddings from Arm 1).

---

## 4. Honest `Law 4` Scope Boundaries & Preregistration Corrections

1. **Novelty Accounting (`N0`):** All results are formally reported at `N0` baseline pending full-text prior-art verification across constructive real analysis / Niven theorems, Galois-descent Schur rings, and spherical covering radii of Coxeter polytopes.
2. **Leech $\Lambda_{24}$ Conditional Geometric Hypotheses (`PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP`):** In `S249Upgrade.lean:1849-1863`, `leech_conditional_spherical_creal_pi_defect` unconditionally replaces the algebraic Chebyshev proxy with `RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect` on `CReal`, while **explicitly retaining** the geometric hypotheses `hdesign` (spherical 11-design degree-9 moment identity), `hrat` (facet-normal rationality $4(c/b)^2 = p_{\mathrm{num}}/q$), and `hhi` ($2p_{\mathrm{num}} \le 3q$). No claim is made that those geometric localization hypotheses are unconditionally discharged in Lean.
3. **Law-4 `H_3` Preregistration Wording Correction (`PREREG_Q128.md` §2.2 item 4):** Pre-execution preregistration text swapped the `H_3` face-hole roles (calling triangular centers the deep hole and pentagonal centers shallow/rational). Arm 3 constructively proves and discloses the true strict angle hierarchy (`NonADECoxeterGeo.lean:743-751`, `NonADECoxeter.lean:489-599`):
   $$\theta_{\mathrm{edge}} = \frac{\pi}{10} \; (18.000^\circ,\; \text{rational}) \;<\; \theta_{\mathrm{tri}} \; (20.905^\circ,\; \notin\mathbb{Q}\pi) \;<\; \theta_{\mathrm{pent}} = \theta_{\mathrm{cov}}(H_3) \; (31.717^\circ,\; \notin\mathbb{Q}\pi).$$
   Both face holes are unconditionally $\pi$-irrational, leaving `H_3`'s Class II verdict unchanged.
4. **Schwarz-Cone Symmetry & Rank-1 Boundary:** `H3_unit_sphere_covering_creal` proves global optimality over the fundamental Schwarz cone (`(1,0,0)`, `(phi^2,1,0)`, `(phi,0,1)`) with $I_h$ tiling of $S^2$ implicit; `all_irreducible_finite_coxeter_pi_dichotomy` uses domains $m \ge 3$ and $n \ge 2$ (rank-1 $A_1=B_1=C_1=I_2(2)$ is trivially Class I outside those bounds).

---

## 5. Exact SHA-256 Artifact & Audit Manifest

| Artifact Path (relative to `expedition/`) | SHA-256 |
| :--- | :--- |
| `track-s260-trigcreal-unconditional-upgrade/PREREG_Q128.md` | `7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf` |
| `track-s260-trigcreal-unconditional-upgrade/INTERPOSE_Q128.json` | `540c297cbbeab0994b2bad1e44c251d1088b398d23b6f39c0afe90fbccad2f2e` |
| `track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json` | `42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369` |
| `track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine/arm1_verify.py` | `f28b87de048324ef7cbd24634c629c61d107092f0a992d8a0efa4d9ea69f2dea` |
| `track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine/STAGE1_VERDICT.json` | `4a8691263ef0561d93dbfb6e0bf5c0901b694edc331bca0a1d348ab5d56cd4cf` |
| `track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine/STAGE1_REPORT.md` | `c3fa889af159db80c6c153c899f3f07a4fd8f4678bb48c66c7e09ea5557babfd` |
| `track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade/arm2_verify.py` | `0481083f4b3517ee04ef66ad887d315dff213723bc5837208f43de9055ae3225` |
| `track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade/THEOREM_UPGRADE_LEDGER_S243_S244.json` | `2fc77656418cd456db7f234da55e4dcc91d7fa7dc728edbdb27d4a378bf09add` |
| `track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade/STAGE1_VERDICT.json` | `5d0bee8e42d874237e1d3c9fbfec4e1e6c2918178f7e69d8ec1124edd592dda7` |
| `track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade/STAGE1_REPORT.md` | `3811d668e941b3a147ea261eaa23fb825e29075aee2e0c763ac17313ac1e0bca` |
| `track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade/arm3_verify.py` | `537f392055a153fa87ae7c24d7dc024d21b9c2e9b1ca35506f3d675370214ee9` |
| `track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade/THEOREM_UPGRADE_LEDGER_S249.json` | `364b3530cebabc3f48943c90c0d0f75a83c455d9346a47fe41cb84d9a7136afc` |
| `track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade/STAGE1_VERDICT.json` | `3ea67a14b61c87b43ab2bcd557a76382b09f2a00d86424c3595e985462f64b51` |
| `track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade/STAGE1_REPORT.md` | `99b66e4af2ab1341cb9226749cc3bdd75c23e37d5774e0c2ffa880c386616522` |
| `verification/reports/AUDIT_S260_Q128_ARM1_R1.md` (`qwen / qwen4-max`) | `dc0b0fc12464168481aabab8cb7c28cd6e2fe4cb28a2853ff2701f1a84392275` |
| `verification/reports/AUDIT_S260_Q128_ARM2_R1.md` (`muse / muse-wonder-full-1.0`) | `0f101e633fcdf2308dbd52079b28b93aeb5f651261a80cfb7b1b6770fbbc9e2d` |
| `verification/reports/AUDIT_S260_Q128_ARM3_R1.md` (`vibe / mistral-large-4-0`) | `d83918f74ec5819b14d6d8ad2a0ba07f73ae0b264fa1fe8cba57d206cccf98bb` |
