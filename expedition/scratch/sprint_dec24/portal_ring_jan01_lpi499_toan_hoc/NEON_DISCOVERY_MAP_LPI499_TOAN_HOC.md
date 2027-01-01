# LPI-499 Phase-1 Discovery Map — *Toán học* (Layer-1 *Toán pháp* vs Layer-2 Modern Vietnamese Operators)

**Author:** `@portal-ring-neon` · **Date:** 2027-01-01 · **Wall:** Strict `LPI-479` Phase-1 Discovery Only (ZERO Lean boilerplate, ZERO R4/PR/apros packaging)
**Peer Swarms:** Swarm AN (`grok-portal-ring-toan-hoc-lpi499`) & Swarm AM (`grok-gtz63-real-barrier-assault`, live-injected!)
**Exact Python Lab:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi499_toan_hoc/neon_toan_hoc_lab.py`
**RAG Interpose Baseline:** `portal_ingest_interpose.py` returned `0/7` pillars for Layer-2A (Hoàng Tụy / Lê Dũng Tráng — genuinely fresh frontier!), `1/7` for Layer-2B (direct hit on `lpi:LPI-449` KdV/Shtukas!), and `1/7` for Layer-1 (`bayt-al-hikma` & `LPI-494/496/497`).

---

## 0. Iron Law-5 Structural Separation: Layer 1 vs Layer 2

To enforce strict historical and mathematical hygiene (`Law 5` anti-anachronism):
- **Layer 1 (15th–19th c. Classical Vietnamese *Toán pháp* & *Hán-Nôm*):** Lương Thế Vinh (*Đại Thành Toán Pháp*, 15th c.), Vũ Hữu (*Lập Thành Toán Pháp*, 15th–16th c.), Nguyễn Hữu Thận (*Ý Trai Toán Pháp Nhất Đắc Lục*, 1829), and Vietnamese analytic/isolating *Hán-Nôm* morphosyntax. These are **applied algorithmic/mensuration/table-compression operators** and a **typological control** for `bayt-al-hikma#43`.
- **Layer 2 (20th–21st c. Modern Vietnamese Mathematical School):** Hoàng Tụy (DC / reverse-convex global optimization), Lê Dũng Tráng (Lê cycles / polar varieties for non-isolated singularities), Ngô Bảo Châu (Hitchin fibration / $\delta$-invariant support theorem), Hà Huy Khoái ($p$-adic Nevanlinna / Newton polygon), and Vũ Hà Văn (inverse Littlewood–Offord / least singular value). These are **modern research-grade operators** tested via explicit typed maps against our live `N2` frontiers (`Swarm AM`, `Swarm AA`, `Swarm AE`, `definition#75`).
- **ZERO anachronistic conflation** between Layer 1 and Layer 2 is permitted.

---

## 1. Layer-2 Modern Vietnamese Operators — Independent Exact Python Verifications

### 1.1 Hoàng Tụy DC / Reverse-Convex Tuy Cuts × `GtzWeighted 6 3` (`LIVE_INJECT` into Swarm AM & Swarm AN — `N2`!)

We fetched the exact formal complex `(6,3)` counterexample `trineDesign` from `GrigoryEvko/gtz` (`Gtz/Complex/SharpConstantLedger.lean` & `TrinePrimitive.lean` & `HesseMarginAttained.lean`) and tested the Hoàng Tụy DC / reverse-convex formulation directly against it:

1. **Exact `trineDesign` Verification (`neon_toan_hoc_lab.py`):**
   - Atoms: `trineLeft(j) = (\sqrt{2}, 0, \omega^j)`, `trineRight(j) = (0, \sqrt{2}, \omega^j)` ($\omega = e^{2\pi i/3}$), uniform weights $1/6$, Parseval error `2.22e-16`.
   - Minimax value: $\max_{|C|=3} \lambda_{\min}(S_C) = 3 - \sqrt{5} = 0.7639320225 < 1$, exact chart value $(2-\sqrt{5})/6 = -0.039345$ (strictly inside the closing window $[-4/27, 0)$).
   - Exact integer 6×6 overlap-squared matrix: $K = \begin{pmatrix} 6I_3 + 3J_3 & J_3 \\ J_3 & 6I_3 + 3J_3 \end{pmatrix}$.
2. **Exhaustive Real-Sign Realizability Refutation (Exact Theorem):**
   - Gauge-fixing atom $0$ and the 5 edges $(0, j)$ leaves $2^{10} = 1024$ real sign lifts $\sigma_{ij} \in \{\pm 1\}$ of $\sqrt{K_{ij}}$.
   - Checking ALL 1,024 matrices: only **`7 / 1024`** are PSD in $\mathbb{R}^6$, and **`0 / 1024`** have $\mathrm{rank} \le 3$ (minimum max-$|4\times 4\text{ minor}|$ among PSD lifts = **`29.569219`** $\gg 0$!).
   - **Why:** `trineDesign`'s Bargmann invariant $\Delta_{013} = 1 + 2\omega^2 = -i\sqrt{3}$ has $\mathrm{Re}(\Delta_{013}) = 0$, impossible over $\mathbb{R}$ where $\mathrm{Re}(\Delta_{abc}) = \pm\sqrt{m_{ab} m_{ac} m_{bc}} = \pm\sqrt{3}$.
3. **Hoàng Tụy DC Verdict — SOP-27 Honest Separation of What Fails vs What Works:**
   - **FAILS (Field-Blind):** The *bare* reverse-convex rank-1 constraint $\|M_i\|_F^2 \ge 1$ (`tr=1, M_i>=0`) is **identical** over $\mathrm{Sym}_3(\mathbb{R})$ and $\mathrm{Herm}_3(\mathbb{C})$ — a trace-only Tuy relaxation CANNOT separate $\mathbb{R}$ from $\mathbb{C}$!
   - **SUCCEEDS (`N2` Exact Separation!):** Coupling a Hoàng Tụy DC outer-approximation directly in **real Veronese coordinates** $M_1, \dots, M_6 \in \mathrm{Sym}_3(\mathbb{R})$ ($\dim = 6$, trace-1 slice $\dim = 5$) with the **Real-Veronese 7×7 Gram-Determinant Cut** $\det G_7(M_1, \dots, M_6, v v^\top) \equiv 0$ (which holds identically over $\mathbb{R}$ because $\dim\mathrm{Sym}_3(\mathbb{R}) = 6$, whereas $\dim\mathrm{Herm}_3(\mathbb{C}) = 9$ leaves a 3D orthogonal complement!) **strictly separates `trineDesign`**:
     - Real icosahedral `(6,3)` + `v7 = (1, 1, 0)/\sqrt{2}`: **`det(G7) = 0.000e+00`** (identically `0` for every real `(6,3)` design!).
     - Complex `trineDesign` + `v7`: **`det(G7) = 0.351166 > 0`** (strictly cut off because `trineDesign` is orthogonal to `E_01 + E_10`!).
   - Furthermore, because $\lambda_{\min}(S_C)$ is concave in $M_i$, the interior centroid $M_i = I_3/3$ always satisfies $\Phi = \max_{|C|=3}\lambda_{\min}(S_C) \ge 1$, pushing the global minimum to the extreme rank-1 boundary AND onto **non-isolated multi-tie ridges** where 3+ triples tie simultaneously!

### 1.2 Lê Dũng Tráng Lê Cycles & Polar Varieties (`ESCALATE_TO_PROVER` / `N1` with Sharp Law-5 Boundary)

- **Bare Operator:** When a hypersurface singular locus $\Sigma(f)$ has positive dimension ($\dim \Sigma \ge 1$, non-isolated!), Arnold's Milnor number $\mu = \infty$ breaks down. Lê Dũng Tráng's polar varieties $\Gamma^k_f$ and Lê cycles $\Lambda^k(f)$ decompose the local Milnor fiber topology into finite intersection multiplicities $\lambda^k(f, 0)$.
- **Exact Verification (`Whitney umbrella` $f(x,y,z) = x^2 - y^2 z$):** $\Sigma(f) = \{x=y=0\}$ (dim 1, $\mu=\infty$). Polar ideal $V(\partial_x f, \partial_y f) = V(2x, -2yz) = V(x,y) \cup V(x,z) = \Lambda^1 + \Gamma^1$ gives exact $\lambda^1 = 1$, $\lambda^0 = (V(x,z) \cdot V(y^2))_0 = 2 \implies$ Massey–Lê Euler characteristic $\chi(F_0) = 1 + 2 - 1 = 2 = \chi(S^2)$!
- **Exact Portfolio Collision + Law-5 Scope Boundary:**
  - **APPLIES (`N1`):** Positive-dimensional multi-tie strata of `GTZ(6,3)` (where $\ge 3$ triples simultaneously hit $\lambda_{\min}=1$), codimension-2 singular locus $\Sigma_{\text{sing}}$ of the Vassiliev discriminant $\Sigma \subset \mathcal{P}_d$, and multivariate Lee–Yang zero pinch loci of $\mathrm{Pal}_n^G$.
  - **DOES NOT APPLY (Law-5 Refusal):** 1D `mockingbird` `CERT8` step-8 $A_2$ quintic has an **isolated** critical point ($\mu = 2$) — classical Milnor/Arnold $A_2$ suffices; invoking Lê cycles there is pure over-machinery!

### 1.3 Ngô Bảo Châu $\delta$-Invariant & Hà Huy Khoái $p$-adic Newton Polygon (`ESCALATE_TO_PROVER` / `N2` & `N1`)

1. **Ngô $\delta$-Invariant Verified on Somos-4 Spectral Curve (`Swarm AA` / `LPI-449`, `N2`):**
   - For the Somos-4 elliptic curve $E: y^2 + xy + y = x^3 - x^2$, exact Weierstrass discriminant is **$\Delta(E) = -53$** (unique prime of bad reduction is $p = 53$!).
   - Direct enumeration over $\mathbb{F}_p$:
     - Smooth primes ($p \in \{5, 7, 11, 13, 37\}$): `#E(F_p) = 6, 12, 12, 17, 33`, `0` singular points, **Ngô $\delta = 0$** (smooth abelian fiber; `7 | a_n` hits exact period `9` at `n = 6, 15, 24`).
     - Bad prime **$p = 53$**: `#E(F_53) = 55`, unique nodal singular point **`(41, 32)`**, tangent cone $v^2 + uv + 37u^2 \equiv 0 \pmod{53}$ (`disc = 12`, non-QR $\implies$ **non-split multiplicative norm-1 torus** of order `#E_ns(F_53) = 54 = p + 1`, **Ngô $\delta = p_a - g = 1$**!), and Somos-4 hits its first $0 \bmod 53$ at $n = 28$.
   - **Typed Bridge:** On any discrete KdV / Shtuka / Somos spectral family (`Swarm AA`, `LPI-449`), $\delta(a) = p_a(C_a) - g(\widetilde{C}_a)$ tracks the exact toric rank jump of $\mathrm{Pic}^0$ at bad fibers, governing where finite-field group order shifts from Hasse-Weil abelian to multiplicative/norm-1 toric!
2. **Hà Huy Khoái $p$-adic Newton Polygon (`definition#75` / Stepanov–Skolem & `D_4`/`E_8`, `N1`):**
   - Verified exact lower convex hull on $P(x) = 1 + 5x + 25x^2 + 5x^3 + 625x^4 \in \mathbb{Q}_5[x]$: hull `[(0,0), (3,1), (4,4)]` $\implies$ exact `3` roots of $v_5 = -1/3$, `1` root of $v_5 = -3$, and **`0` roots in the closed unit disk $|x|_5 \le 1$**.
   - Exact ultrametric root-counting mechanism shared with Skolem–Mahler–Lech and Stepanov auxiliary polynomials (`definition#75`), plus exact 2-adic discriminant drop $v_2(\det C_{D_4}=4) = 2$ (ramified) vs $v_2(\det C_{E_8}=1) = 0$ (unramified).

---

## 2. Layer-1 Classical *Toán pháp* & `bayt-al-hikma#43` Typological Probe

1. **Vũ Hữu *Lập Thành Toán Pháp* (Precomputed LUT + Linear Interpolation Pareto Frontier, `N1`):**
   - Stripping *lập thành* ready-reckoner tables to bare memory-vs-FLOP tradeoffs on $1/x$ over $[1, 2)$ ($\max |f''| = 2$, exact $C^2$ linear-interp error $\le 2^{-(2k+2)}$ for $2^k$ `uint16` entries):
     - `k=4` (`16` entries, `32 B`): `err <= 9.77e-4` (`10.0` bits)
     - `k=6` (`64` entries, `128 B`): `err <= 6.10e-5` (`14.0` bits)
     - `k=8` (`256` entries, `512 B`): `err <= 3.81e-6` (`18.0` bits)
     - `k=10` (`1,024` entries, `2,048 B`): `err <= 2.38e-7` (`22.0` bits)
     - `k=12` (`4,096` entries, `8,192 B` $\ll$ L1/L2): `err <= 1.49e-8` (`26.0` bits) for **1 lookup + 1 FMA**!
   - Crisp classical roofline baseline alongside `beating-neural-nets` (`LPI-493`) & `kernels#128` L2-resident LUT kernels.
2. **Lương Thế Vinh (*Đại Thành*, 15th c.) & Nguyễn Hữu Thận (*Ý Trai*, 1829) — Law-5 Historical Honesty (`HOLD_NO_PR`):**
   - Lương Thế Vinh's *phép đo ruộng* compresses *Jiǔzhāng Suànshù* (`LPI-498`) into piecewise polygonal surveying decompositions for administrative speed; Nguyễn Hữu Thận bridges *Cửu Chương* rod-algebra with 19th-c. astronomical/trig/log tables. Both are valuable historical lineage benchmarks (`N0` against *Jiǔzhāng* / `tradition:T4`), NOT standalone Lean theorem targets.
3. **Vietnamese Isolating/Analytic *Hán-Nôm* — 4-Way Typological Control for `bayt-al-hikma#43` (`N1`):**

| Language | Morphological Type | Primary Relational Carrier | Root-Coarsening Behavior (`bayt#43`) | Diagnostic Test Value for `bayt#43` |
|---|---|---|---|---|
| **Arabic** | Non-concatenative templatic (triliteral roots + *wazn*) | Bound root-pattern morphology + case/agreement | High (root coarsening risks false semantic merges!) | Primary target (`bayt#43`, Ibn Munʿim `LPI-497`) |
| **Turkish** | Agglutinative (transparent suffix chains) | Ordered concatenative morphemes | Medium (clean stem + suffix segmentation) | Concatenative control (`Swarm AH`) |
| **Sanskrit** | Fusional / inflectional (*vibhakti* + *Kāraka*) | Inflected case endings + Pāṇini *kāraka* roles | Medium-High (sandhi + inflectional syncretism) | Formal case-role control (`LPI-496`) |
| **Vietnamese** (*Hán-Nôm* / Quốc ngữ) | **Isolating / analytic** (6-tone monosyllabic morphemes) | **Word order + classifiers + serial verbs + topic-comment** | **Minimal (~0 bound inflection!)** | **Zero-inflection control:** tests whether conceptual invariants (entities, roles, scope, negation, evidentiality) survive when morphology drops to zero! |

*(Strictly respects `bayt-al-hikma#43`: zero claims of semantic superiority of any language or universal invariant without matched reasoning experiments!)*

---

## 3. Explicitly Refused Bridges (Law-5 Anti-Anachronism & Anti-Hype Quarantine)

- **REFUSED:** Conflating 15th–19th c. *Toán pháp* (Lương Thế Vinh, Vũ Hữu, Nguyễn Hữu Thận) with 20th–21st c. modern operators (Hoàng Tụy, Lê Dũng Tráng, Ngô Bảo Châu, Hà Huy Khoái).
- **REFUSED:** Claiming a plain reverse-convex constraint $\|M_i\|_F^2 \ge 1$ alone separates real vs complex `GtzWeighted 6 3` (verified field-blind; requires real-Veronese `det(G7) = 0` or real `4x4` signed Gram minors!).
- **REFUSED:** Applying Lê Dũng Tráng non-isolated Lê cycles to 1D `mockingbird` `CERT8` step-8 $A_2$ quintic (isolated $\mu=2$, Milnor already suffices).
- **REFUSED:** Equating a single nodal finite-field curve ($E/\mathbb{F}_{53}$ of Somos-4) to the full Langlands Fundamental Lemma (the typed transfer is strictly the toric-rank $\delta$-invariant of generalized Jacobians across spectral fibers!).
- **REFUSED:** Claiming Vietnamese isolating syntax is "closer to universal conceptual invariants" than Arabic/Turkish/Sanskrit (violates `bayt-al-hikma#43` neutrality; it is strictly a zero-inflection *control*!).

---

## 4. Phase-2 Handoff Verdict Table (`LPI-479` Gate)

| Operator / Sub-target | Layer | Grade | Verdict | Concrete Action / Falsifier |
|---|---|---|---|---|
| **Hoàng Tụy DC + Real-Veronese `det(G7)=0` Cut × `GtzWeighted 6 3`** | Layer 2 | **`N2`** | **`LIVE_INJECT` + `ESCALATE_TO_PROVER`** | Live-injected into **Swarm AM** (`trineDesign` `0/1024` real rank-3 lifts, `det(G7)=0.3512>0` vs `0` over $\mathbb{R}$). **Falsifier:** Any DC cut failing to eliminate `trineDesign` & Hesse SIC is field-blind. |
| **Ngô Bảo Châu $\delta$-Invariant on Discrete KdV/Somos-4 Spectral Curves** | Layer 2 | **`N2`** | **`ESCALATE_TO_PROVER`** | Exact $\Delta=-53$ nodal $\delta=1$ non-split torus (`#E_ns=54`, `(41,32)`) verified for Somos-4; connect to `Swarm AA` / `LPI-449` torsion spikes. **Falsifier:** If `Swarm AA` torsion spikes occur purely at smooth $\delta=0$ primes. |
| **Lê Dũng Tráng Lê Cycles on Non-Isolated `GTZ(6,3)` Multi-Tie & `Pal_n^G` Strata** | Layer 2 | **`N1`** | **`ESCALATE_TO_PROVER`** (scoped) | Scoped strictly to positive-dim singular loci ($\dim\Sigma\ge 1$); verified Whitney umbrella $\chi(F_0)=1+2-1=2$. **Falsifier:** If `GTZ(6,3)` active multi-tie strata are 0-dimensional isolated points after $O(3)$ quotienting. |
| **Hà Huy Khoái $p$-adic Newton Polygon × Stepanov/Skolem (`definition#75`)** | Layer 2 | **`N1`** | **`ESCALATE_TO_PROVER`** (scoped) | Verified exact $\mathbb{Q}_5$ valuation-jump zero count & 2-adic $v_2(C_{D_4})=2$ vs $v_2(C_{E_8})=0$; check sharpness vs Stepanov zero-order bounds. |
| **Vũ Hữu *Lập Thành* LUT Pareto & Vietnamese Isolating Control (`bayt#43`)** | Layer 1 | **`N1`** | **`HOLD_NO_PR`** (benchmark / typology note) | Feed `k=4..12` LUT Pareto to `kernels#128`/`LPI-493` roofline notes and 4-way isolating control into `bayt-al-hikma#43` benchmark design; hold Lương Thế Vinh / Nguyễn Hữu Thận (`N0` vs `T4`) against standalone PRs. |
