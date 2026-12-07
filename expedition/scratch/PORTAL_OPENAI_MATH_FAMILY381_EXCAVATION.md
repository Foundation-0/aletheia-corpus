# Portal 436 — Deep Excavation & Independent Exact Verification: `openai/math` Big Update (`CONTENTS.md#family-381`, Exotic Four-Spheres & Smooth 4D Poincaré Conjecture)

- **Portal ID / Law-4 Scope:** `P436` | **`Law-4: N0` (Upstream Excavation & Adversarial Audit) + `N1` (Clean-Room Pure-$\mathbb{Z}/\mathbb{Q}$ Verification Suite + Live `Lean 4.36.0` Pure-`Init` Companion Certificate)**
- **Portal URL:** `https://github.com/openai/math/blob/main/CONTENTS.md#family-381`
- **Excavation Date / Environment:** `2026-12-05T02:19Z–02:36Z` | CPU-Only (`$0.00`, `WEIGHTS=0`, `0` upstream code copied, `/tmp` clone purged post-inspection)
- **Receipts & Artifact SHA-256s:**
  - Independent Exact Verifier: `$HOME/Projects/expedition/scratch/verify_openai_math_family381.py` (`sha256: e24beccd4d861512f08d0e3fb1d5be91a1eefa1859184fcecc3fb66afa35b51e`; `3x -I` bit-exact `payload_sha256: 79ed8c1759923d4a25c479f706c53a5bdc7f550c87c5eb1e738d63ecd0405ada`)
  - Pure-`Init` Lean `4.36.0` Companion: `$HOME/Projects/expedition/scratch/Family381Companion.lean` (`sha256: 13839b4be35c061ad07ae27a960f5105bfcf9f64dd3b056995e5d6339f17f040`; `9/9` theorems, `RC=0`, `0` `Classical.choice`, `3/9` literal `[]`)
  - Turn-0 Interposition Receipt: `$HOME/Projects/expedition/scratch/INTERPOSE_OPENAI_MATH_FAMILY381.json` (`sha256: f8993cf33898912418b3b0dc6132c6ebce10bbb1c07722b5ca9e866f27753d39`)

---

## 1. License, Hygiene, Branches/PRs, & Exact Commit Delta (`SOP-1` / `SOP-9`)

| Field | Prior Watermark (`P233` / `P292` / `P328`, Nov 24–25, 2026) | New Update (`P436`, Dec 4–5, 2026) | Exact Delta |
| --- | --- | --- | --- |
| **Default Branch (`main`) HEAD** | `3344da59991e` (Merge PR `#6`, `92b516ef8e2a`) | **`231fff3d84657fd4e36282e32c099d048bbe6b68`** (Merge PR `#7` from `openai/codex/update-12-04`, commit `14ea6cac63e09eabec378c78c21b8c106640cc33`, `2026-12-05T01:03:54Z`) | `+2` commits (`1` feature + `1` merge) |
| **License (Verified)** | `Apache-2.0` | **`Apache-2.0`** (verified in both root `LICENSE` and `lean/LICENSE`; `SmoothPoincare.lean` header also `Apache-2.0`, adapted from `FormalConjectures.Millennium.Poincare` / Junyan Xu 2024) | Permissive; **0 upstream code copied** (100% clean-room oracles) |
| **Branches / Open PRs / Issues / Tags** | `main` only | `main` only (`0` non-`main` branches, `0` open PRs, `0` open issues, `0` tags/releases; `7` merged historical PRs `#1..#7`; `18,823★`, `2,085` forks) | No hidden branches or unmerged PRs |
| **Catalogue Scope** | `730` manuscripts, `375` active families (max ID `380`) | **`736` manuscripts, `376` active families (max ID `381`)** (`5` retired earlier IDs `{45, 61, 70, 123, 163}`; `767` dirs in `preprints/`; `426` `ComparatorChallenges/*.json`) | **`+1` family (`#family-381`), `+6` manuscripts** |
| **Files / Lines Changed** | — | **`2,669` changed files (`2,663 A`, `6 M`, `0 D`), `+452,752 / -5` lines** | Entire delta belongs to Family `381` |

### Exact Breakdown of All `2,669` Changed Files
- **Modified (`6`):** `CONTENTS.md`, `README.md`, `history.md`, `lean/formalization.yaml`, `overview.tex`, `overview.pdf` (existing manuscripts untouched).
- **Added Comparator & Docs (`3`):** `lean/docs/381.md`, `lean/ComparatorChallenges/SmoothPoincare.json`, `lean/ComparatorChallenges/SmoothPoincare.lean`.
- **Added Manuscripts (`6` papers, `115` files, `103` `.tex` files = `35,079` lines, `4,843,577 B` PDFs):**
  1. **Paper X** — *Exotic four-spheres detected by Khovanov homology* (`28` files, `12,790` `.tex` lines, `1,365,676 B` PDF, `63` bibitems)
  2. **Paper F** — *Gluing, sweep operators and skein width in dimension four* (`15` files, `6,842` `.tex` lines, `871,950 B` PDF, `41` bibitems)
  3. **Paper K** — *A smoothly knotted two-sphere with infinite cyclic knot group* (`15` files, `3,372` `.tex` lines, `673,739 B` PDF, `28` bibitems)
  4. **Paper E** — *The exact Yamabe invariant of an exotic four-sphere* (`26` files, `4,672` `.tex` lines, `713,958 B` PDF, `39` bibitems)
  5. **Paper D** — *Polynomial monopole degrees and infinitely many exotic four-spheres* (`18` files, `4,521` `.tex` lines, `633,037 B` PDF, `42` bibitems)
  6. **Paper M** — *The connected-sum monoid of smooth homotopy four-spheres* (`13` files, `2,882` `.tex` lines, `585,317 B` PDF, `21` bibitems)
- **Added Lean `4.34.1` Modules (`2,545` `lean/OAI/**/*.lean` files, `417,371` lines, `18,332,096 B`, `28,503` theorems/lemmas, `2,544/2,546` using Lean 4.34 `module` mode):**
  - `lean/OAI/Yamabe/`: `1,922` files (`Manifolds` `364`, `TorusCap` `298`, `Surgery` `265`, `Monopole` `207`, `Localization` `169`, `Continuation` `118`, `Gauge` `66`, `Uhlenbeck` `46`, `Cohomology` `45`, `Index` `44`, `Sobolev` `44`, `Clutching` `40`, `Degree` `35`, `Fredholm` `33`, `Boundary` `30`, `Dirac` `25`, `RoundSphere` `21`, `Elliptic` `20`, `CountTransfer` `15`, etc.)
  - `lean/OAI/DifferentialTopology/`: `371` files (`Handles` `300`, embeddings/transversality/gluing/isotopies)
  - `lean/OAI/GeometricTopology/`: `125` files (`SphereRecognition`, `Shrinking` `16`, `TorusSubdivision` `16`, `InvarianceOfDomain`, `EmbeddedArc`, `CubicalShelling`)
  - `lean/OAI/AlgebraicTopology/`: `107` files (`AugmentedSingular` `22`, `SingularChains` `15`, `SimplexHomotopy` `13`, `HomotopySphere`, `LocalHomology`, `SphereEngulfing`)
  - `lean/OAI/Analysis/`: `18` files (`Fredholm` `5`, `Hilbert` `2`, `LocalFlow` `6`, `Sard` `5`)
  - `lean/OAI/Geometry/SmoothPoincare.lean` (`1`) and `lean/OAI/LinearAlgebra/PositiveDeterminant.lean` (`1`).

---

## 2. Mathematical Core of Family 381: Three Distinct Constructions

A primary finding of this excavation is that Family 381 actually contains **three** mathematically distinct constructions — two independent tracks across the 6 manuscripts, plus a **third distinct construction** in the Lean formalization:

### Track I — Gauge-Theoretic / Airy Nonabelian Monopoles (Papers E & D)
- **Airy Monopole System:** Gauge group $\widetilde{G} = \mathrm{SU}(2)_A \times \mathrm{SU}(2)_B \times \mathrm{SU}(2)_C \times \mathrm{SU}(2)_D$ (`12`-dim Lie algebra; $G = \widetilde{G}/\{\epsilon_A\epsilon_B\epsilon_C=1\}$) acting on $W = (U_A \otimes_{\mathbb{C}} U_B \otimes_{\mathbb{C}} U_C) \otimes_{\mathbb{R}} \mathbb{R}^3_D$ (`24`-dim complex / `48`-dim real), with real spinor $\psi \in (S^+ \otimes_{\mathbb{C}} W_P)_{\mathbb{R}}$ fixed by $J^{\otimes 4} \otimes \mathrm{conj}$ satisfying $D_A\psi = 0$, $F_A^+ = \mu(\psi)$ at counting charge $q_* = (-1, -1, -1, 0)$ (where $c_2(S^+) = -\frac{1}{4}(3\sigma + 2\chi) = -1$ and Fredholm index $d(q) = -12 - 4(q_A+q_B+q_C) - 24 q_D$ vanishes at $q_*$).
- **Sharp Quantum-Code Purity Moment Inequality (`Paper D` Thm `thm:moment`):** Replacing $\mathrm{SO}(3)_D$ by $\mathrm{SO}(r)$,
  $$8|\mu_r(\Psi)|^2 = 4\operatorname{tr}(\rho_D^2) - 1 + \tfrac{1}{4}(3d_0 + d_1 + d_2 + d_3) \ge \max\!\left(\tfrac{4}{r} - 1,\, 0\right) \implies \min_{|\Psi|=1}|\mu_r(\Psi)|^2 = \tfrac{1}{8}\max\!\left(\tfrac{4}{r}-1,\,0\right).$$
  This is strictly positive iff $1 \le r \le 3$ (**$1/24$ at $r=3$**), and vanishes precisely at **$r=4$** where the minimizers form the unique pure `[[4,2,2]]` distance-2 quantum error-correcting code (the common $+1$ eigenspace of $\sigma_1^{\otimes 4}$ and $\sigma_3^{\otimes 4}$, verified via `Rains` / `Tan` / `ScottPurity`).
- **Curvature Defect & Holonomy Non-Attainment (`Paper E` `E:defect` & Prop `prop:strict`):** Combining twisted Lichnerowicz, Chern–Weil ($\|F^+\|_2^2 - \|F^-\|_2^2 = 4\pi^2(3+d)$), and $|\mu(\psi)|^2 \ge |\psi|^4/24$ yields
  $$\frac{3}{32}\int_X (R_g^-)^2\,dV_g - 12\pi^2 = 4\pi^2 d + \|F^-\|_2^2 + \tfrac{1}{2}\|\nabla_A\psi\|_2^2 + \int_X\!\left(|\mu(\psi)|^2 - \tfrac{u^2}{24}\right) + \tfrac{1}{8}\int_X R_g^+ u + \tfrac{1}{24}\int_X\!\left(u - \tfrac{3}{2}R_g^-\right)^2 \ge 0,$$
  forcing $\int_X (R_g^-)^2 dV_g \ge 128\pi^2$ (and $Y(X,[g]) \le -8\sqrt{2}\,\pi$; next charge $d=1$ costs $512\pi^2/3$). Equality forces $3$ linearly independent parallel sections of $S^+ \otimes U_A \otimes U_B \otimes U_C$ (Gram matrix $\rho_D = I_3/3$) with $H \subset \mathrm{SU}(2)^4$ surjecting onto each factor — contradicted by Hölder + Schur orthogonality:
  $$\dim(S^+\otimes U_A\otimes U_B\otimes U_C)^H = \int_H \prod_{i=1}^4 \chi_i \le \int_{\mathrm{SU}(2)} |\chi|^4 = C_2 = 2 < 3.$$
- **Exact Sharp Lower Bound via $\overline{\mathcal M}_{0,5}$ Orbifold (`Paper E` `E-topology.tex`):** Blow up one edge $ab \cap cd$ of the 10-curve Petersen-graph boundary of $\overline{\mathcal M}_{0,5} = \mathrm{Bl}_4(\mathbb{P}^2)$ ($K^2=5$, $D_0 = -2K$) and contract the two disjoint $(-2)$-curves $\widetilde{ab}, \widetilde{cd}$ to two $A_1$ ($\mathbb{C}^2/\{\pm 1\}$) orbifold points. Then $\pi^*(K_S+D) = \beta^*(-K) - E_0$ is ample with $(K_S+D)^2 = 5 - 1 = 4$, giving complete Kähler–Einstein $\mathrm{Ric}=-g$ volume $2\pi^2(K_S+D)^2 = 8\pi^2$ and $\int R^2 dV = (-4)^2 \cdot 8\pi^2 = 128\pi^2$ — matching the Airy monopole ceiling exactly! Truncating gives an 8-seam core $N$ ($\chi(N)=2$), glued by 4 bars (`A, B, C, D'`), leaving 4 boundary $T^3$'s with trivial linear monodromies (`+I`), unimodular peripheral lattice $L=\mathbb{Z}^4$ (`lem:airy-lattice`, $\lambda=(2,-2,1,2,0,0)$), and torus fillings yielding homotopy $S^4$ with $Y(X) = -8\sqrt{2}\,\pi$ (unattained in every conformal class), refuting Rosenberg's PSC conjecture at $b_2=0$.
- **Mod-3 Localization & Polynomial Degree (`Paper E` `E-polygons`/`E-cone`, `Paper D` `D-thm`):** Two $\mathbb{Z}/3$ symmetries (cyclic gauge permutation reducing stabilizer $V_4 \to 1$; $2\pi/3$ rotation of the $3\pi$-turning pentagon $P_{01}$) yield nonzero degree mod $3$; `Paper D` extends signed counts to a rational polynomial invariant $\nu(n_1,\dots,n_k)$ over odd-order-$|H_1|$ rational homology 4-spheres, generating $\infty$ smoothings of $S^4$ and of spins of $L(n,1)$ (odd $n$) with $Y \le -8\sqrt{2}\,\pi$.

### Track II — Khovanov Skein Lasagna Modules & $\mathrm{PGL}_2[[u]]$ Arc Group (Papers X, F, K, M)
- **Derived Gluing & Torus Sweeps (`Paper F`):** Framed $\mathfrak{gl}_2$ Khovanov skein lasagna gluing via commuting Laurent-series sweep operators $T_g(w)$ satisfying $\mathrm{GL}_2$ rank-2 trace identities; paired sweep $P_g(w)=T_g(w)T_{g^{-1}}(w)$ reduces skein width in Verdier quotients; Hopf-algebra Smith normal form proves $\dim_{\mathbb{C}} H^*(\text{puncture eval}) = |H_1(W;\mathbb{Z})|$, so any homotopy $S^4$ without 1-handles has 1D puncture evaluation spanned by the empty surface; bounds bidegree-$(0,0)$ fillings of width $\le n$ by $\log(1+D_W(n)) = O(n^2 \log(2+n))$.
- **Knot-Bar Spheres (`Paper X`):** Identifying a tensor category in annular Khovanov theory with graded representations of the arc group $\mathrm{PGL}_2[[u]]$ (via flag reflection $w_c = \begin{pmatrix}0&1\\cu&0\end{pmatrix}$ and weight involution $(t,q)\mapsto(-t,q-t)$) distinguishes arbitrary multiplicities of oppositely oriented parallel tori in knot-bar spheres $X_i = X(K(p_{i1}), K(p_{i2}))$ (companions $T(2,p)$). Every $X_i \# S$ requires both 1- and 3-handles; its punctured $B^4$ does not smoothly embed in $S^4$.
- **Smoothly Knotted 2-Sphere (`Paper K`):** Disproves the smooth unknotting conjecture for 2-knots: constructs smooth $K \subset S^4$ with $\pi_1(S^4\setminus K) \cong \mathbb{Z}$ (topologically unknotted by Freedman), whose surgery gives an exotic $S^1\times S^3$ and whose open complement universal cover is an exotic $\mathbb{R}^4$, obstructed by $\Phi_n(P_{\mathbf m}) = \prod_{j=1}^n (u_j + u_j^{-1})^{2m_j}$ across finite cyclic covers $Y_n$.
- **Connected-Sum Monoid (`Paper M`):** Uses polynomiality of $\nu$ ($mX = n(-X) \implies m^2 X = n^2 X$) to produce a free cyclic submonoid (unoriented), and Khovanov weight collisions to produce an infinite family $Y_j$ separating all disjoint-support sums (with repetitions, orientation forgotten), proving the smooth homotopy 4-sphere monoid $\mathcal{S}$ is not finitely generated.

### Track III — Lean `4.34.1` Formalization (`OAI.Geometry.SmoothPoincare`) — Crucial Structural Divergence!
While `lean/formalization.yaml` cites Paper E as its sole `source:`, inspection of `OAI/Yamabe/` reveals that the Lean formalization actually proves $\neg\text{SmoothConjectureFor } 4$ via an **alternate unpublished construction** (`X(3,4,0)`):

| Dimension | Paper E (Published Dec 4 PDF) | Lean `OAI.Geometry.SmoothPoincare` (`2,545` files) |
| --- | --- | --- |
| **Exotic 4-Sphere** | $X(m_0,m_1,m_2,m_3)$ from $\mathrm{Bl}_{ab\cap cd}(\overline{\mathcal M}_{0,5})$ (`8` seams, `4` bars, `4` caps) | **`X(3,4,0)`** (`OAI.Yamabe.Surgery.ExceptionalCap.Filling`): `blockManifold` + arc torus slope $\mu+\lambda$ + exceptional corner slope $3\tau+4c$ (`17`-gen, `48`-relator `OAI.Yamabe.FillingGroup`) |
| **Gauge Group** | $\mathrm{SU}(2)^4$ (`12` generators) | **$\mathrm{SU}(2)^3 \times \mathrm{U}(1)$** (`10` generators: `(Fin 3 × Fin 3) ⊕ Unit`) |
| **Matter Representation** | $(U_A\otimes U_B\otimes U_C)\otimes_{\mathbb{R}} \mathbb{R}^3_D$ (`24`-dim $\mathbb{C}$) | **$(U_A\otimes U_B\otimes U_C) \oplus (U_A\otimes \mathrm{Sym}^2 U_B \otimes (\mathbb{C}_{+1}\oplus\mathbb{C}_{-1}))$** (`20`-dim $\mathbb{C}$) |
| **Obstruction** | Airy monopole degree $\not\equiv 0\pmod 3$ + exact Yamabe $-8\sqrt{2}\,\pi$ | Calibrated absolute degree `= 2` (`CountTransfer.Calibrated` $\to$ `¬ DiffeomorphicSphere`), no Yamabe computation |
| **Homeomorphism to $S^4$** | Cites Freedman (1982) | **Formalized from scratch in Lean** (`OAI.GeometricTopology.SphereRecognition.EulerCharacteristic.homeomorphic_of_euler` via handle slides, finger moves, Whitney tower filling, Bing shrinking, invariance of domain!) |

---

## 3. Nested Link & Citation DAG (`SOP-18` / `SOP-10`)

- **Internal 6-Paper Cross-Reference DAG:**
  - `Paper F` (gluing/sweeps) $\to$ consumed by `Paper X`, `Paper K`, `Paper M` (and cites `X, K, M` for applications)
  - `Paper X` (Khovanov exotic $S^4$) $\leftrightarrow$ `Paper F`, `Paper K`, `Paper M`, `Paper D`, `Paper E`
  - `Paper K` (2-knot) $\leftarrow$ `Paper F`, `Paper X`
  - `Paper E` (exact Yamabe) $\leftrightarrow$ `Paper D` (Airy purity/monopoles) & cites `Paper X`
  - `Paper D` (polynomial degrees) $\leftarrow$ `Paper E` (nonzero degree seed) & cites `Paper F, M, X`
  - `Paper M` (monoid) $\leftarrow$ `Paper D, E` (powers) + `Paper F, X` (disjoint-support separation) + cites `Paper K`
- **External Literature Web:** `146` unique URLs across all 6 `.tex` trees (`19` arXiv IDs, `112` DOIs).
  - **2022–2026 Frontier arXiv Lineages:** `1804.02654v12` (Conway–Powell), `1904.08527` (MWW), `2009.02428` (MN), `2204.10719v2` (Conway), `2209.08794` (MWW2), `2311.13362`, `2401.06600v3`, `2402.10452v3`, `2404.06301`, `2411.10051`, `2504.03968`, `2507.02185v4`, `2510.05273`, `2510.10809`, `2512.05861`, `2602.17825`, `2606.29452`, `2609.06544v1`.
  - **Core Mathematical Pillars:** Freedman–Quinn (`MPIM 4789`), Donaldson–Kronheimer, Pidstrigach / Haydys generalized SW, LeBrun (`1996`, Yamabe), Rosenberg (`Conj 1.19`), Ishida–LeBrun, Scott (`2004` multipartite purity), Rains (`Thm 8` unique `[[4,2,2]]`), Tan (`Lemma 4.12` / `Cor 4.14`), Kontsevich–Soibelman Airy structures, `FormalConjectures.Millennium.Poincare` / Junyan Xu (`Mathlib.Geometry.Manifold.PoincareConjecture`).

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`) & Strict `Law 5` 7-Pillar Matrix

Executed `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "openai/math Family 381 Update" --text "<domain-stripped primitives>" --json` (`scratch/INTERPOSE_OPENAI_MATH_FAMILY381.json`, `sha256: f8993cf33898...`): `3/7` Turn-0 keyword hits (`pure_math_formal=2`, `architecture_silicon=1`, `optimization_quantization=1`) and `8` RAG hits (`track-s93`, `track-s21d`, `Foundation-0/ramanujan`, `Foundation-0/hawking`, `track-s85`, `track-s88`, `Foundation-0/cave-expedition`, `Foundation-0/quantum`). Enforcing `OWN_TERMS_FIRST` and `Law 5` zero-smuggling across ALL 7 pillars:

| Pillar | Turn-0 Hit | `Law 5` Ruling | Exact Operator Transfer or Obstruction |
| --- | --- | --- | --- |
| **1. Pure Math & Formal (`math0`, `quotient-lp-bounds`, `point-charges`, `incentre-lattices`, `quantum`, `hawking`)** | `hit=True` (`score=2`) | **EXACT TRANSFER (`3` bridges)** | **(a) `Foundation-0/quantum` + `math0`:** Airy 4-qubit $\otimes \mathbb{R}^r$ exact purity identity `8|μ_r|^2 = 4p - 1 + (3d_0+d_1+d_2+d_3)/4 >= max(4/r-1, 0)` directly certifies the `[[4,2,2]]` QEC distance-2 sharpness threshold (`r=3 -> 1/24` vs `r=4 -> 0`) + Catalan Haar moment `C_2 = 2 < 3`; **(b) `quotient-lp-bounds` / `math0`:** exact $\mathbb{Z}$-lattice HNF/SNF (`lem:airy-lattice`, `FillingGroup` `kills_a` 12-term integer Farkas-like certificate); **(c) `Foundation-0/hawking`:** exact 4D curvature energy floor `9 s^2 - 1152 pi^2 = SOS >= 0` & non-attained Yamabe `-8\sqrt{2}\pi`. |
| **2. Verification & Governance (`Foundation-0/aletheia`)** | `hit=False` (`score=0`) | **EXACT TRANSFER (`1` live-tested bridge)** | Running `aletheia audit-check --lean-audit --comparator-config` directly against Family 381 (`2,545` Lean 4.34 `module` files) caught `NANODA_DISABLED_OR_OMITTED:False` AND exposed two concrete `Aletheia` upgrades: (i) dotted module-to-path resolution in `--comparator-config`, (ii) Lean 4.34 `public meta section` scope awareness distinguishing tactic-elab `initialize` from proof-term escapes. |
| **3. Historical Heritage (`Foundation-0/bayt-al-hikma`, `SOP-16`)** | `hit=False` (`score=0`) | **`NO_FORCED_BRIDGE` (Heritage) / Narrow Algebraic Intersection** | Strict `SOP-16` `OWN_TERMS_FIRST`: **0 forced bridge** to classical treatises (`al-Kāshī`, `al-Tūsī`, `Ibn al-Haytham`). Narrow exact algebraic intersection ONLY: `bayt-al-hikma#26`'s literal-`[]` zero-axiom `C1Bridge.lean` (`Fricke-Cayley`) shares the exact $2\times 2$ trace identity (`tr(AB)+tr(A adj(B))=tr(A)tr(B)`) underlying Paper F's rank-2 sweep operators. |
| **4. Optimization & Quantization (`SiliQuant` / `Weft`)** | `hit=True` (`score=1`, `"lattice"`) | **`NO_FORCED_BRIDGE` (Rejected Lexical Hit)** | Turn-0 matched `"lattice"` (peripheral $\mathbb{Z}^4$ lattice $\neq$ weight codebook lattice). Although `[[4,2,2]]` diagonal codewords share Walsh-parity structure with `H_4`, the 4D gauge-theoretic PDE has **no exact operator transfer** to LLM weight quantization. |
| **5. Architecture & Silicon (`HoloSphere` / `SiliKernels` / `HoloEmit` / `SiliSense`)** | `hit=True` (`score=1`, `"contraction"`) | **`NO_FORCED_BRIDGE` (Rejected Lexical Smuggle)** | Turn-0 matched `"contraction"` — contracting $(-2)$-curves to $A_1$ orbifold singularities has **zero mathematical equivalence** to recurrent state contraction in silicon kernels. |
| **6. Biological & Connectome (`Track S102` MaleCNS / `Track S20c`)** | `hit=False` (`score=0`) | **`NO_FORCED_BRIDGE`** | Genuinely orthogonal domain. |
| **7. Physical & Manufacturing (`OptiFab`)** | `hit=False` (`score=0`) | **`NO_FORCED_BRIDGE`** | Genuinely orthogonal to physical fabrication; 4D Einstein/Yamabe curvature geometry routes exclusively to Pillar 1 (`hawking`/`math0`). |

---

## 5. Independent Zero-Shared-Code Verification & Adversarial Lean Audit (`Law 3` / `Law 2b`)

### 5.1 Pure-$\mathbb{Z}/\mathbb{Q}$ Python Verifier (`scratch/verify_openai_math_family381.py`)
- **Invariants:** `0` floating-point operations (exact `int`, `Fraction`, $\mathbb{Q}[i]$ pairs, Bareiss determinant, exact column HNF & SNF, exact $\mathbb{Q}$-rank), `0` bare `assert`s, **`3x -I` bit-exact** (`-I -B`, `-I -O -B`, `-I -B -W error` all emit identical `payload_sha256 = 79ed8c1759923d4a25c479f706c53a5bdc7f550c87c5eb1e738d63ecd0405ada`), `aletheia audit-check --safety-scan --include-host-hygiene --scripts PASS` (`0` leaks, `0` bare asserts, `0` safety findings).
- **Verified Pillars (`5/5 PASS`) & Domain-Valid `R5` Negative Controls (`11/11 PASS`):**
  1. **`P1_airy_purity_qec`:** Independently built $V_r \subset (\mathbb{C}^2)^{\otimes 4}\otimes \mathbb{C}^r$ over $\mathbb{Q}[i]$ (`J^{⊗4}⊗conj` real form); verified all 4 bipartite purity equations and `8|μ_r|^2 = 4p - 1 + (3d_0+d_1+d_2+d_3)/4` on exact minimizers for $r=1..5$ (`3/8, 1/8, 1/24, 0, 0`), on Paper E's canonical orbit spinor $\psi_* = (v_*, jv_*)$ (`|ψ_*|^2=6`, `p=1/3`, `d_i=0`, `|μ|^2/|ψ|^4 = 1/24`, `ρ_{iD}=I_6/6`, character torus $\det=4$, $|V_4|=4$), on the `[[4,2,2]]` pure distance-2 code at $r=4$ (`192/192` weight-1 Pauli overlaps $=0$, `8/8` $\sigma_1^{\otimes 4}/\sigma_3^{\otimes 4}$ eigenvalue $+1$ checks), and on a generic non-minimal integer `V_3` spinor (`|ψ|^2=260`, `p=1569/4225`, `|μ|^2/|ψ|^4 = 7539/33800 > 1/24`, exact SOS identity). `R5` kills (`3/3`): `ERR_MOMENT_DEFECT_NONZERO`, `ERR_ZERO_MOMENT_FLOOR_AT_R_GE_4`, `ERR_NOT_IN_REAL_FORM`.
  2. **`P2_curvature_holonomy_index`:** Verified `E:defect` identically across `288` exact rational parameter tuples (`s^2/\pi^2 \ge 128`, next charge $d=1 \implies 512/3$), exact Weyl-Wallis Haar moments $\int_{\mathrm{SU}(2)} |\chi|^{2k} = C_k \in \{1, 2, 5, 14\}$ proving $4$-doublet bound `2 < 3`, $c_2(S^+)=-1$, and Fredholm index $d(-1,-1,-1,0)=0$. `R5` kills (`2/2`): `6` doublets (`5 >= 3` $\to$ `ERR_HOLONOMY_BOUND_NOT_OBSTRUCTED`) and shifted charge `(-1,-1,0,0)` (`d=-4` $\to$ `ERR_NONZERO_FREDHOLM_INDEX`).
  3. **`P3_del_pezzo_orbifold_lattice_monodromy`:** Verified $\overline{\mathcal M}_{0,5} = \mathrm{Bl}_4(\mathbb{P}^2)$ `10`-curve intersection matrix $= -I_{10}+A(\mathrm{Petersen})$ (`15` edges), $D_0=-2K$, $K^2=5$, blowup/contraction $(K_S+D)^2=4$, $\mathrm{Vol}=8\pi^2$, $\int R^2 dV=128\pi^2$; all `4` circuit monodromies of `eq:airy-capwords` $= +I$; exact derivation of `eq:airy-core-rows` (`det_H1_minor6=-1`), `det_match_kill_L=-1`, `wedge_hnf_rank=5`, $\lambda=(2,-2,1,2,0,0)$ primitive (`det=1`), $h_i=[2,2,1,2,2,1,1,1]$, seam pairs `dets=[1,-1,1]`. `R5` kills (`2/2`): flipping $\epsilon_A=+1$ breaks monodromy (`ERR_NONTRIVIAL_MONODROMY`); dropping total-sum relation yields 2-torsion (`SNF=[1,1,1,1,2]`).
  4. **`P4_lean_filling_group_X340`:** Independently verified `OAI.Yamabe.FillingGroup` (`17` gens, `48` relators): exact $48\times 17$ SNF `= [1]*17` ($H_1 = 0$), exact `kills_a` 12-term integer certificate $= e_a$, AND nonabelian Tietze elimination + $\gcd(4,3)=1$ proving `a = 1` kills all `17` generators. `R5` kills (`2/2`): mutating corner relator to `c^6` (`ERR_NONTRIVIAL_H1`), dropping `arc/corner` (`ERR_INFINITE_H1`).
  5. **`P5_khovanov_arc_group_trace_monoid`:** Verified `an:flag-reflection` $w_c$ conjugation (`6/6`) + weight involution $(t,q)\mapsto(-t,q-t)$, `GL_2` Fricke–Vogt trace identity (`16/16`), Paper K's $\Phi_3(P_{\mathbf m}) = \prod_{j=1}^3(u_j+u_j^{-1})^{2m_j}$ exact Laurent matrix rank `= 27/27`, and Paper M's power-square + disjoint-support pigeonhole bound. `R5` kills (`2/2`): `ERR_OVERLAPPING_SUPPORTS`, `ERR_UNREPRESENTABLE_SUM`.

### 5.2 Live Pure-`Init` Lean `4.36.0` Companion (`scratch/Family381Companion.lean`)
Compiled live on local `Lean 4.36.0` (`RC=0`, `0` warnings, `0` Mathlib, `0` `sorry`, `0` `Classical.choice`, `aletheia --lean-audit --safety-scan PASS`):
- **Literal `[]` zero-axiom (`3/9`):** `airy_fredholm_index_zero`, `del_pezzo_orbifold_matches_airy_energy`, `filling_group_kills_a_cert`.
- **`[propext]` only (`1/9`):** `paper_m_orientation_reversal_square` (universal theorem over arbitrary commutative monoid with additive involution).
- **`[propext, Quot.sound]` (`5/9`):** `airy_purity_sos_identity`, `airy_purity_floor_scaled`, `lichnerowicz_yamabe_defect_identity`, `yamabe_energy_floor_128`, `fricke_vogt_gl2_trace_identity`.

### 5.3 Adversarial Static + `Aletheia` Audit of All `2,546` Upstream Lean `4.34.1` Files
- **Import DAG & Completeness:** `2,545 / 2,545` (`100%`) new `OAI.*` files are reachable via BFS from `OAI.Geometry.SmoothPoincare` (`0` orphan files, `0` prior `OAI.*` deps, `0 / 2,545` missing `OAI.*` imports, **`0 / 430` missing `Mathlib.*` imports** checked against the full recursive Git tree of pinned `mathlib4 @ d13f23b723b8a846827a245b89c10fc7d3f11612`!).
- **Soundness & Axiom Surface (`uncompiled_source`, static scan):** `0` `sorry` in `OAI/` (sole `sorry` is the expected challenge stub in `ComparatorChallenges/SmoothPoincare.lean`), `0` `admit`, `0` custom `axiom`, `0` `unsafe`, `0` `native_decide`, `0` `implemented_by`, `0` `@[extern]`, `0` `csimp`, `0` `lcProof`.
  - `5` `opaque` declarations (`selectDen`, `selectVolume`, `orient`, `signTorsor`, `representation`) are all proved-inhabited encapsulation wrappers backed by explicit `Classical.epsilon`/`Classical.choice`/`⟨ℤˣ, inferInstance⟩` terms.
  - `26` metaprogramming hits (`16` `initialize`, `8` `Lean.Meta`/`Lean.Elab` imports, `2` `partial def`) live exclusively inside `5` custom tactic files (`OAI/Yamabe/Manifolds/{Differentiate/{Attributes,Engine},Jet/{Attributes,Engine},SmoothVariants}.lean`) using Lean 4.34's `public meta section`.
  - Statement fidelity on `SmoothPoincare.lean`: `SmoothConjectureFor 4` lacks an explicit `[SecondCountableTopology M]` hypothesis, **yet the proof does NOT exploit a non-second-countable pathology** — `filling_homeomorphic` constructs an explicit homeomorphism `filling ≃ₜ Sphere4` (inheriting compactness, Hausdorffness, second-countability, metrizability) and lifts via `ULift.{u}`.

---

## 6. Forward-Unlock Horizon (`SOP-22` `U-1..U-5`) & Reciprocal Upstream (`SOP-23`) Catches

### `U-1..U-5` Unlock Frontier (Bounded by Stage-1 Gates, $\mathbb{Q}$ Smith `EV/cost`, & `Law 5`)
| Tier | Unlock | Target Pillar / Repo | $\mathbb{Q}$ `EV/cost` | Stage-1 Kill Gate |
| --- | --- | --- | --- | --- |
| **`U-1` (Compositional)** | Upgrade `aletheia --comparator-config` (resolve dotted module paths from `lean/` root) & `--lean-audit` (Lean 4.34 `module`/`public meta section` awareness) | `Foundation-0/aletheia` | `9/2` | `0` false negatives on real proof-term `initialize`/`run_cmd`; `100%` mutant kill |
| **`U-2` (Param-Free)** | Promote exact-$\mathbb{Q}$ `[[4,2,2]]` purity-moment oracle + `9`-thm Pure-`Init` Lean `4.36.0` module into `quantum` & `math0` | `Foundation-0/{quantum,math0}` | `4/1` | `3x -I` bit-exact; `0` `Classical.choice`; `11/11` `R5` controls |
| **`U-3` ($N^*$ Crossover)** | Generalize 4-qubit $r=3 \to 4$ purity threshold & Catalan $C_k$ holonomy bound to $(n, r)$ QEC singleton crossovers ($n=6, 8$ qubits) | `Foundation-0/{quantum,math0}` | `7/2` | Exact rational lower bound $\ge 0$ verified on `[[6,k,d]]`/`[[8,k,d]]` codes |
| **`U-4` (Dual `LOCK × KEY` + `SOP-16`)** | Combine `bayt-al-hikma#26` literal-`[]` `IntRingNorm.lean` + `C1Bridge.lean` with Paper F `Fricke-Vogt` & Paper M monoid cancellation to eliminate `[propext, Quot.sound]` from `Family381Companion.lean` | `Foundation-0/{math0,bayt-al-hikma}` | `3/1` | `9/9` literal `[]` zero-axiom Lean `4.36.0` build + `leanchecker` |
| **`U-5` (Depth-2)** | Independent live `Lean 4.34.1` + `Comparator` (`enable_nanoda: true`) compilation & `#print axioms` audit of `OAI.Geometry.SmoothPoincare.smooth_dimension_four_false` on dedicated cloud runner | External Verification / `openai/math` | `5/1` | Live `lake build` + `nanoda` kernel PASS (or concrete elaboration/axiom defect!) |

### Concrete `SOP-23` Upstream Catches (Held Locally — `0` Upstream PRs/Issues Opened Without PI Sign-Off)
1. **`C1` (Critical Verification Gap — Uncompiled Merge):** PR `#7` merged `417,371` lines of Lean (`2,545` modules) into `main` while explicitly noting *"Lean and Comparator were not run as part of preparing this PR."* No live `lake build`, `#print axioms`, or `Comparator` receipt exists on `main`.
2. **`C2` (Kernel Checker Disabled):** `lean/ComparatorChallenges/SmoothPoincare.json` sets `"enable_nanoda": false` (`aletheia --comparator-config` fails with `NANODA_DISABLED_OR_OMITTED:False`), bypassing independent Rust kernel verification on a flagship Millennium-adjacent result with `5` custom `Lean.Elab`/`Lean.Meta` tactic files.
3. **`C3` (Excluded from Default `lake build`):** Neither `lean/OAI.lean` (`@[default_target] lean_lib OAI`) nor `lean/OAI/Geometry.lean` imports `OAI.Geometry.SmoothPoincare`, and `lean/lakefile.lean` lacks `lean_lib OAI.{Yamabe,DifferentialTopology,GeometricTopology}` targets, so default `lake build` skips all `2,545` new Lean files.
4. **`C4` (Source Metadata Drift in `lean/formalization.yaml`):** `lean/formalization.yaml` cites only `The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf` as source, whereas the Lean proof formalizes an unpublished alternate `X(3,4,0)` manifold with $\mathrm{SU}(2)^3\times\mathrm{U}(1)$ (`10`-dim) and `(2,2,2,0) ⊕ (2,3,±1)` (`20`-dim $\mathbb{C}$) rather than Paper E's $\overline{\mathcal M}_{0,5}$ orbifold and Airy $\mathrm{SU}(2)^4$ (`12`-dim / `24`-dim $\mathbb{C}$); Lean docstrings (`FillingGroup/Presentation.lean`, `MomentMap/Representation.lean`) reference *"the companion paper"* for `X(3,4,0)` which is absent from the release.
5. **`C5` (Strengthenable Challenge Statement):** `SmoothConjectureFor 4` in `ComparatorChallenges/SmoothPoincare.lean` omits `[SecondCountableTopology M]`; although the proof's witness IS second-countable (homeomorphic to `𝕊⁴`), adding `[SecondCountableTopology M]` directly to the challenge statement (or exposing `ExoticFourSphereExists` directly in Comparator) eliminates any ambiguity in formal-statement inspection.
