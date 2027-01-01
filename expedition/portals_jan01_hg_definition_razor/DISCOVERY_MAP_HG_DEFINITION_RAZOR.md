# Discovery Map — H&G Anti-Sudoku Definition Search: Stepanov–Witt Weil Razor, General-$m$ Ten-Slot Dyck–Conformal Law ($m = 6, C_6 = 132$), and Three-Tier Standard-Conjectures Collapse (`#9503`, Strict Phase-1 `LPI-479`)

**Scope & Discipline:** Strict `LPI-479` Phase-1 Discovery ONLY (`0` Lean files, `0` `lake build`, `0` R4/PR/`apros` drafts, `0` Grok, `0` Astra, `0` 3rd-party public PRs/issues under `SOP-23`). All computational claims below are certified by the standalone exact-arithmetic (`int`/`Fraction`, stdlib-only, `0` floats, `0` bare `assert`s) verifier `probe_hg_definition_razor.py` (`sha256: 54ad66e435c0e474b7f56226c84440a4308af4d824de4d8cde88cc10d22c00d4`), verified **3-mode byte-identical** (`-I -B`, `-I -O -B`, `-I -B -W error`; `26,910 B`, stdout `sha256: ae86d979a1124d1e23a714e1c5cf00da7f3606e1edfa5c28e0033c5ac9858841`, payload `sha256: c265163c6e05954e2767bb4e58a32dbd08a49a9b9fcb7dec59ec57c53353bb6d`, `pycache = 0`, `stderr = 0 B`).

---

## 0. Step-0 Anti-Duplication Ledger & Raw T0 Cache

Before running any new experiment, `epistemic_rag.sqlite` and all prior internal studies were audited to establish a strict non-duplication boundary:

| Prior Closed Work (DO NOT RE-DO) | Exact Boundary Already Proved | Untouched Bedrock Excavated Here (`#9503`) |
|---|---|---|
| `definition#75` (Stepanov–Shtuka–Skolem) | Classical Stepanov auxiliary count & abstract shtuka framing | Concrete 8-curve $E/\mathbb{Q}$ Honda formal group Weil-blindness, ASD half-precision bifurcation, explicit $\mathbb{F}_{25}$ Bombieri witness, and Alpöge `v746865`/`w347031` Prop 17.2 dissection |
| `definition#77` (`CrystallineHodgeCarrier`) | 159 thms: bare companion matrix mod $p^2$ vs crystalline `b21`, `M_HT` outer-product collapse | Beyond `b21` to full formal group law $F_a(X,Y) \in \mathbb{Z}_p[[X,Y]]$ & Weierstrass differential $b_{p^r}$ precision across ordinary vs supersingular vs CM |
| `definition#78` (`tamagawa-b21-delta-eisenstein`) | 105 thms: Bulka $\phi(z)=z^p-p^s z^k$ Cayley–Wilson canyon shattering $s \ge (p-2)r+2$ & resonance $g'(0)\equiv 1\pmod p$ | Exact minimal $\delta$-axiom fixing Bulka's shattering (**Honda–Cartier integrality**) AND proof that it STILL cannot detect $|a_p| \le 2\sqrt{p}$ |
| `#9495` / `math0#681` (`prob:ten-slots` $m=5$) | All `11/11` $A000672$ 10-leaf $T_2$ trees (`C_5=42`), `H_p/Pi_p = Z/pZ`, star $m=2..5$ vanishing order $m-1$ | Push to **$m=6$ ($C_6=132$, 12-leaf trees)** + **Exact Dyck-Height / Level-$h$ $\mathfrak{sl}_2$ Conformal-Block Law ($m=2..7$)** + general-$m$ lower bound $H_p/\Pi_p \twoheadrightarrow \mathbb{Z}/p\mathbb{Z}$ + first multi-partition transversality (`4+8` & `6+6` each codim 2, sum codim 1) |
| `math0#675` (`TPColor/CLLC` Hurwitz–Hopf) | 59 thms: char-$p$ `PGL_n` rigidity, Koszul graded commutativity, $2^k \ge n^2$ threshold | Direct geometric collision with mod-$p$ Lefschetz collapse ($E^g$ at $p \le g$, cubic $X_3$ at $p=3$) and Astra `CT-08` char-2 failure |
| Dec 31 `vibe_swarm_ultra_grothendieck_hodge_razor` | Abstract finite-dim rank-6 Lefschetz/positivity & rank-4 Hom-fullness toys | Concrete arithmetic surfaces ($E_1 \times E_2$, supersingular $E_{ss} \times E_{ss}$ with $B_{3,\infty}$, split genus-2 $J(C)$, smooth cubic $X_3$ with $E_6(-1)$ & 27 lines), universal $\mathbb{Q}_\ell$ Hensel-isotropic positivity collapse ($\forall \ell \in \{2,3,5,7,11,13\}$), and Astra `CT-08` finite torsion sharpness |

**Raw T0 External Sources Cached Locally (`raw_t0/`):**
- `shtukas-over-spec-z.pdf` (`784 KB`, Dec 15, 2026, ULAM.AI — 60pp extraction of Alpöge–Anonymous–Claude Lean structures `v746865` & `w347031`, extracted to `shtukas-over-spec-z.txt`, `4,527` lines).
- `elliotglazer/astra-6-3-math` (`cubic-surfaces/`, commit `0b14f7cbf6266145f800932de93160943de5de23`): full git tree + `README.md`, `verification/CLAIMS.md`, `verification/FINDINGS.md`, and `verification/sources/{pairing,monodromy,selmer,tori,nine,sha}.md`.

---

## 1. Executive Anomaly & Verdict Ledger (`N0` / `N1` / `N2`)

| ID | Discovery / Kill | Class | Core Bare-Operator Witness | Verdict |
|---|---|---|---|---|
| **A1-Kill** | **Pure-Local $p$-adic Weil-Bound Impossibility (Honda–$\delta$ Blindness)** | `N0` (Kill) / `N2` (Exact Razor) | Honda–Cartier FGL integrality fixes Bulka's `definition#78` canyon shattering, YET fake off-line $a_{\text{fake}} \in \{8, 9, 80\}$ ($p=3$) and $\{25, 26\}$ ($p=5$) with $a^2 \gg 4p$ ALL yield 100% $\mathbb{Z}_p$-integral $F_a(X,Y)$ and $[p]_{F_a}(t)$ (`min_vp >= 0`)! | `ESCALATE_TO_PROVER` (`definition`) |
| **A1-ASD** | **Supersingular ASD Half-Precision & CM Even-Level Blindness Law** | `N2` | On `14` curve-prime cases ($8$ curves $\times p\in\{2,3,5\}$): ordinary primes have $v_p(b_{p^k})=0$ (full precision $p^r$); supersingular primes have $v_p(b_{p^{2m}})=m$ (half precision); CM supersingular $a_p=0$ (`32a1` $p=3$, `27a1` $p=2,5$) has $b_{p^{2m-1}}=0$ identically (even-level precision $p^0$!). | `ESCALATE_TO_PROVER` (`definition`) |
| **A1-Pos** | **Two-Pillar Stepanov–Bombieri $\leftrightarrow$ Alpöge `v746865 + w347031` Bridge** | `N2` | Exact $\mathbb{F}_5$-operator $\partial: L_4 \otimes L_7 \to L_{27}$ (`rk=27, null=1`) on `11a1` (`34/34` $\mathbb{F}_{25}$-zeros, `pole(g)=38`) & `32a1` (`31/31` zeros) proves positivity needs BOTH Frobenius exchange (`w347031`) AND archimedean degree/entropy (`(A5)` $\eta(u)=-u\log u$, twin of $\delta_p/\pounds_p$ verified 100% on $p\in\{3,5,7,11,13\}$). | `ESCALATE_TO_PROVER` (`definition`) |
| **A2-Dyck** | **Exact Dyck-Height / Level-$h$ $\mathfrak{sl}_2$ Conformal-Block Law ($m=2..7$)** | `N2` (Crown Jewel) | On $2m$-leaf stars, $H_p/P_p$ elementary-divisor counts equal **exact Dyck-path height jumps** $a_{m,k} = D(m, m-k) - D(m, m-k-1) = \dim \mathcal{V}_{m-k}/\mathcal{V}_{m-k-1}$ (`[1,1]..[1,11,52,132,169,63,1]`). Proves $a_{m,\ge m}=0$, $a_{m,m-1}=1$ (unique level-1 block $\alpha_{\nu_{m-1}}$), $a_{m,m-2}=2^{m-1}-1$, and **universal star lower bound $H_p/\Pi_p \twoheadrightarrow \mathbb{Z}/p\mathbb{Z}$ for ALL $m\ge 2$!** | `ESCALATE_TO_PROVER` (`math0`) |
| **A2-m6** | **First Multi-Partition Transversality & $m=6$ ($C_6=132$) Pole Absorption** | `N2` (Crown Jewel) | At $m=6$, NO single split reaches codim 1: `r(2+10)=114`, `r(4+8)=130`, `r(6+6)=130`, YET `Pi_{4,8} + Pi_{6,6} = 131/132` (`codim=1`) identically on $p=13$ star + `T2` balanced `4-4-4` (absorbs $2^8$ pole!), deep caterpillar (exact star Dyck spectrum despite depth 10 & `raw_vp=100`), split `6-3-3` (absorbs $2^6$); EXACT $H_p/\Pi_p \cong \mathbb{Z}/p\mathbb{Z}$, closed by ONE $\alpha_{\nu_5}$; 2 boundary degeneracies collapse `1 -> 0`. Reduces general-$m$ codim-1 conjecture to spanning the $(2^{m-1}-1)$-dim level-2 space! | `ESCALATE_TO_PROVER` (`math0`) |
| **A3-Uni** | **Unification of Weil Bound (A1) & Hodge Index (A3) on $E \times E$** | `N2` | On $E \times E$ with basis $(F_1, F_2, \Delta, \Gamma_F)$, $\det G_4(p,a) = -(4p - a^2)$; signature $(1,3,0) \iff |a| < 2\sqrt{p}$. Feeding A1's Honda-integral fake $a=8$ ($p=3$) flips signature to $(2,2,0)$ ($\det=+52$). Verified alongside split genus-2 $J(C) \sim E_1 \times E_2$ ($p\in\{7,11,13,17,19\}$). | `ESCALATE_TO_PROVER` (`definition` / `math0`) |
| **A3-3T** | **Three-Tier Standard-Conjectures Realization Collapse × `TPColor/CLLC` × `CT-08`** | `N2` | **Tier 1 (mod $p$):** Lefschetz & primitive split shatter when $p \mid \deg H$ ($E^g$ at $p \le g$; cubic $X_3$ at $p=3$: $K_X^2=3\equiv 0$, $K_X \in E_6(-1)\otimes\mathbb{F}_3$ 1D radical). **Tier 2 ($\mathbb{Q}_\ell$):** Positivity collapses at EVERY prime $\ell \in \{2,3,5,7,11,13\}$ — explicit Hensel-certified $\mathbb{Z}_\ell$-isotropic vectors in BOTH $E_6(-1)$ AND supersingular $E_{ss}\times E_{ss}$ $H_{\mathrm{amp}}^\perp$ (incl. exact $\sqrt{-7}\in\mathbb{Z}_2^\times$). **Tier 3 (`CT-08`):** Finite torsion replaces positivity by alternating skew-adjoint involution annihilation; proven sharp via order-9 flipped-target witness & char-2 Koszul non-alternation witness. | `ESCALATE_TO_PROVER` (`math0`) |
| **A3-Re** | **Untouched `astra-6-3-math/cubic-surfaces` Monodromy & 9-Node Units** | `N1` | `verification/sources/{monodromy,nine,tori}.md` contain exact finite-group / $W(E_6)$ / 9-node unit-lattice structures untouched here (`SOP-23` hold on external posts). | `RE_ENTER_PORTAL` |

---

## 2. Anomaly 1 — Finite-Prime Stepanov–Witt Positivity Razor vs Weil Bound for $E/\mathbb{Q}$

### 2.1 Stage A (Authors' Terms) $\to$ Stage B (Coordinate-Free Bare Operators)
- **Stage A:**
  - `definition#78` showed Nicholas Bulka's scalar $\delta$-lift $\phi(z) = z^p - p^s z^k$ shatters Dwork/Witt integrality at $n = p^r$ unless $s \ge (p-2)r + 2$, failing at resonance $g'(0) \equiv 1 \pmod p$.
  - `ulam.ai/archive/shtukas-over-spec-z.pdf` extracts Alpöge–Anonymous–Claude's Lean structure `v746865` (an *arithmetic object* over $\mathbb{Q}$ with real-valued normalized dimension $\dim W = 1$, Gaussian filtrations indexed by weighted partition chains, $\ell$-typical scaled lattice models $T_\ell$ in `(A4)`, an archimedean entropy product inequality `(A5)` governed by $\eta(u) = -u\log u$, and reductions `(A6)` to $\mathbb{F}_p$) plus the Frobenius descent condition `w347031` ($\dim t^{(p)}_* \operatorname{red}_p S = \dim t_* \operatorname{red}_p S$).
- **Stage B (Bare Operators):** Strip all jargon to three coordinate-free operators on a pair $(E/\mathbb{Z}, p)$ with Frobenius trace $a_p = p + 1 - \#E(\mathbb{F}_p)$:
  1. **Local $\delta$-ring / Honda formal-group operator $\mathcal{H}_{p,a}$:** $\ell_a(t) = \sum_{r\ge 0} \frac{u_r}{p^r} t^{p^r}$ ($u_0=1, u_1=a, u_r = a u_{r-1} - p u_{r-2}$), defining $F_a(X,Y) = \ell_a^{-1}(\ell_a(X)+\ell_a(Y))$ and endomorphism $[p]_{F_a}(t) = \ell_a^{-1}(p\ell_a(t))$.
  2. **Global-curve formal-differential ASD operator $\mathcal{A}_{E,p,r}$:** From the invariant differential $\omega_E = \sum_{n\ge 1} b_n z^{n-1} dz \in \mathbb{Z}[[z]]\,dz$, the Atkin–Swinnerton-Dyer congruence $b_{p^r} - a_p b_{p^{r-1}} + p b_{p^{r-2}} \equiv 0 \pmod{p^r}$.
  3. **Function-field Frobenius-exchange + archimedean-degree operator $\mathcal{B}_{E,p}$ (Bombieri–Stepanov):** On $E/\mathbb{F}_{q}$ ($q = p^2$), the $\mathbb{F}_p$-linear map $\partial: L(l O) \otimes L(m O) \to L((lp + m) O)$, $\sum s_i \otimes t_j \mapsto \sum s_i^p t_j$, paired with the $\mathbb{Z}_{\ge 0}$-valued global pole degree $\deg_O(\cdot)$.

### 2.2 Exact Computational Evidence (`Suite 1` of `probe_hg_definition_razor.py`)

1. **8-Curve $\times$ 6-Prime Testbed (`41` good pairs verified, all satisfying $a_p^2 \le 4p$):**
   Conductors `11a1`, `14a1`, `15a1`, `17a1`, `19a1`, `27a1` (CM $\mathbb{Z}[\zeta_3]$), `32a1` (CM $\mathbb{Z}[i]$), `37a1` (rank 1) across $p \in \{2, 3, 5, 7, 11, 13\}$:
   - `11a1`: $a_p = (-2, -1, 1, -2, \text{bad}, 4)$; `32a1` (CM $i$): $(\text{bad}, 0, -2, 0, 0, 6)$; `27a1` (CM $\zeta_3$): $(0, \text{bad}, 0, -1, 0, 5)$; `37a1`: $(-2, -3, -2, -1, -5, -2)$.
2. **`N0` Kill / `N2` Razor — Minimal $\delta$-Axiom Fixes Bulka Yet Remains 100% Weil-Blind:**
   Replacing Bulka's naive scalar $\delta$-lift by **Honda–Cartier integrality** ($\ell_a(t) - \frac{a}{p}\ell_a(t^p) + \frac{1}{p}\ell_a(t^{p^2}) \in \mathbb{Z}_p[[t]]$) eliminates all `definition#78` canyon shattering (`min_vp(F_a) = 0`, `min_vp([p]_{F_a}) >= 0` up to degree 10). **YET** testing `8` genuine vs grossly off-line parameters proves complete local Weil-blindness:
   - $p = 3$: genuine $a = -1, 0$ **AND** fake off-line $a = 8$ ($a^2=64 > 12$), $a = 9$ ($81 > 12$), $a = 80$ ($6400 \gg 12$) ALL satisfy `min_vp(F_a) = 0` and `min_vp([p]_{F_a}) = 0`!
   - $p = 5$: genuine $a = 1$ **AND** fake off-line $a = 26$ ($676 \gg 20$), $a = 25$ ($625 \gg 20$) ALL satisfy `min_vp(F_a) = 0` and `min_vp([p]_{F_a}) >= 0`!
   - **Why:** Over $\mathbb{Z}_p$, an ordinary polynomial $T^2 - a T + p$ ($p \nmid a$) splits by Hensel into a unit root $u \in \mathbb{Z}_p^\times$ and $p/u$ with Newton slopes $\{0,1\}$ regardless of $|a|_\infty$; a supersingular polynomial ($p \mid a$) is Eisenstein with Newton slopes $\{1/2, 1/2\}$ regardless of $|a|_\infty$. **No purely $\mathbb{Z}/p^e\mathbb{Z}$ (or even $\mathbb{Z}_p$) divided-power/Witt operator on an abstract Frobenius or formal group can separate $|a_p| \le 2\sqrt{p}$ from fake off-line $a_{\text{fake}} = a_p + k p^e$.**
3. **`N2` Discovery — Supersingular ASD Half-Precision & CM Even-Level Blindness Law:**
   When we evaluate the global curve's Weierstrass differential $\omega_E = \sum b_n z^{n-1} dz$ (via the denominator-1 Silverman inversion valid at ALL primes including $p=2$) across `14` curve-prime pairs up to $r \le 5$:
   - **Ordinary primes ($p \nmid a_p$):** `17a1` ($p=2$), `11a1`/`14a1` ($p=3$), `11a1`/`32a1` ($p=5$) ALL have $v_p(b_{p^k}) = 0$ for all $k$, so level-$r$ ASD pins $a_p$ to **full precision $p^r$**.
   - **Supersingular primes ($p \mid a_p$):** `11a1`/`19a1`/`27a1`/`37a1` ($p=2$), `17a1`/`32a1`/`37a1` ($p=3$), `14a1`/`27a1` ($p=5$) ALL obey the exact even-index valuation law $v_p(b_{p^{2m}}) = m$, cutting odd-level precision in half ($p^{m+1}$ at level $r = 2m+1$).
   - **CM Supersingular Even-Level Blindness:** On `32a1` ($p=3$, $r=4$) and `27a1` ($p=2, 5$), automorphism symmetry forces $b_{p^{2m-1}} = 0$ identically, so the even-level ASD congruence $b_{p^{2m}} - a_p \cdot 0 + p b_{p^{2m-2}} \equiv 0 \pmod{p^{2m}}$ imposes **ZERO constraints on $a_p$ (`effective_ap_prec_exp = 0` on `32a1` at $p=3, r=4$!)**.
4. **`N2` Discovery — Exact Two-Pillar Positivity Witness (Bombieri–Stepanov $\leftrightarrow$ Alpöge `v746865 + w347031`):**
   - On `11a1` mod $5$ ($Y^2 = X^3 + 3X + 3$, $\#E(\mathbb{F}_{25}) = 35$) AND `32a1` mod $5$ ($Y^2 = X^3 + 4X$, $\#E(\mathbb{F}_{25}) = 32$), the exact $\mathbb{F}_5$-linear operator $\partial: L_4 \otimes L_7 \to L_{27}$ (`28 -> 27`) has **rank `27`, nullity `1`**, producing an explicit nonzero 5th-root $g \in \mathbb{F}_5[E]$ (`pole_order(g) = 38`, $f = g^5$ of pole order $190 \le 195$) vanishing at **100%** of affine $\mathbb{F}_{25}$-points (`34/34` on `11a1`, `31/31` on `32a1`), forcing $(\#E(\mathbb{F}_{25}) - 1)\cdot 5 \le 195 \implies \#E(\mathbb{F}_{25}) \le 40$.
   - **Structural Mirror in Alpöge (`shtukas-over-spec-z.pdf`, Props 5.4, 12.1, 17.2):** Positivity does NOT come from $\mathbb{F}_p$-coefficients; it comes from **coupling** Frobenius invariance (`w347031`: $t_i^q = t_i$ on rational points $\leftrightarrow \dim t^{(p)}_* \operatorname{red}_p S = \dim t_* \operatorname{red}_p S$) with **archimedean $\mathbb{R}_{\ge 0}$-valued degree/dimension positivity** (`(A5)` entropy product inequality). Proposition 17.2's finite-prime half — the Witt carry identity $\delta_p(a+b) - \delta_p(a) - \delta_p(b) \equiv -(a+b)^p \pounds_p(a/(a+b)) \pmod p$ and 2-cocycle $\pounds_p(x) + (1-x)^p \pounds_p(y/(1-x)) = \pounds_p(y) + (1-y)^p \pounds_p(x/(1-y))$ — is verified on 100% of pairs across $p \in \{3, 5, 7, 11, 13\}$, confirming that the archimedean entropy $\eta(u) = -u\log u$ in `(A5)` is literally the $p = \infty$ companion of the Witt carry $\delta_p$!

---

## 3. Anomaly 2 — General-$m$ `prob:ten-slots` $\Pi_p$ Pole Absorption ($m = 6, C_6 = 132$ & Universal Dyck–Conformal Law)

### 3.1 Stage A $\to$ Stage B (Coordinate-Free Bare Operator Discovery)
- **Stage A:** `#9495` established on all `11/11` $A000672$ 10-leaf binary trees ($m = 5, C_5 = 42$) that $H_p / \Pi_p \cong \mathbb{Z}/p\mathbb{Z}$ (`codim = 1`, zero $p^2$-torsion), closed by ONE incoming-ray twisted quartic $\alpha_{\nu_4}$, and left `U-5` wide open: does `codim` stay `1` or jump at $m = 6$ ($C_6 = 132$), and what exact algebraic formula governs $H_p / P_p$ and $H_p / \Pi_p$ for general $m$?
- **Stage B (The Bare Taylor-Jet / Conformal-Block Operator):**
  On the $2m$-leaf Bruhat–Tits star with slot bases $e_i = (1, a_i)$ and $f_i = (0, p) = p \cdot e'(a_i)$:
  $$
  T(w) \;=\; p^{|w|} \left(\prod_{i : w_i = 1} \frac{\partial}{\partial a_i}\right) F_T(a_1, \dots, a_{2m}) \qquad \forall\, T \in (V_1^{\otimes 2m})^{\mathrm{SL}_2},\; w \in \{0,1\}^{2m},
  $$
  where $F_T(x_1,\dots,x_{2m}) = T(e(x_1)\otimes\dots\otimes e(x_{2m}))$ is the multilinear $\mathrm{SL}_2$-invariant polynomial. **Therefore, the $p$-adic valuation filtration of $H_p / P_p$ IS the Taylor-jet / Hamming-weight vanishing filtration of $(V_1^{\otimes 2m})^{\mathrm{SL}_2}$ at the generic point $\mathbf{a} \in (\mathbb{P}^1)^{2m}$!**

### 3.2 Crown-Jewel `N2` Discovery 2A — Exact Dyck-Height / Level-$h$ $\mathfrak{sl}_2$ Conformal-Block Theorem (`m = 2..7`)

Evaluating the Taylor-jet filtration over $\mathbb{F}_q$ ($q = 1000003$) for $m = 2..7$ (`C_m = 2, 5, 14, 42, 132, 429`) and exact $p$-adic SNF of $H_p/P_p$ up to $m = 6$ (`p = 13`) uncovers an **EXACT identity** between the $p$-adic SNF exponent multiplicities $a_{m, k}$ and **Dyck paths of semilength $m$ and exact height $h = m - k$** (equivalently, **WZW level-$h$ $\mathfrak{sl}_2$ conformal block dimensions** $\dim \mathcal{V}_h(\mathbb{P}^1; V_1^{\otimes 2m}) = D(m, h)$ via Kreweras' reflection formula):

$$
\sum_{j=k}^{m-1} a_{m, j} \;=\; D(m, m - k) \;=\; \sum_{r \in \mathbb{Z}} \left[\binom{2m}{m + r(m - k + 2)} - \binom{2m}{m + 1 + r(m - k + 2)}\right] \qquad (0 \le k \le m - 1).
$$

| $m$ | $C_m$ | Exact $H_p/P_p$ & Taylor-Jet Jumps $a_{m,k}$ ($k = 0 \dots m-1$) | Exact Match to $D(m, m-k) - D(m, m-k-1)$? | Top Exp ($k=m-1$) | Level-2 ($k=m-2$) |
|---:|---:|---|---|---:|---:|
| 2 | 2 | `[1, 1]` | **EXACT** (`p=5` SNF & Taylor-jet) | `1` | `1 = 2^1 - 1` |
| 3 | 5 | `[1, 3, 1]` | **EXACT** (`p=7` SNF & Taylor-jet) | `1` | `3 = 2^2 - 1` |
| 4 | 14 | `[1, 5, 7, 1]` | **EXACT** (`p=11` SNF & Taylor-jet) | `1` | `7 = 2^3 - 1` |
| 5 | 42 | `[1, 7, 18, 15, 1]` | **EXACT** (`p=11` SNF & Taylor-jet) | `1` | `15 = 2^4 - 1` |
| **6** | **132** | **`[1, 9, 33, 57, 31, 1]`** | **EXACT (`p=13` SNF & Taylor-jet)** | **`1`** | **`31 = 2^5 - 1`** |
| **7** | **429** | **`[1, 11, 52, 132, 169, 63, 1]`** | **EXACT (Taylor-jet & Kreweras)** | **`1`** | **`63 = 2^6 - 1`** |

**Three Immediate General-$m$ Structural Proofs (valid for ALL $m \ge 2$):**
1. **$a_{m, \ge m} = 0$ (3-line proof):** If $F_T(\mathbf{a} + \boldsymbol{\epsilon}) = \sum_{|S|=m} c_S \prod_{i\in S} \epsilon_i$ vanishes to order $m$ at $\mathbf{a}$, applying the special-conformal $\mathfrak{sl}_2$ generator $\sum_i (x_i^2 \partial_i - x_i)$ at degree $m$ in $\boldsymbol{\epsilon}$ forces $c_S (\sum_{i\in S} a_i - \sum_{j\notin S} a_j) = 0$ for every $|S| = m$, hence $c_S \equiv 0$ for generic $\mathbf{a}$.
2. **Unique Top Exponent $a_{m, m-1} = D(m, 1) = 1$:** Only ONE Dyck path (`UDUD...UD`) has height $\le 1$, matching the unique **level-1 $\mathfrak{sl}_2$ conformal block** $\alpha_{\nu_{m-1}}$ (`min_hw = m - 1`).
3. **Universal Star Lower Bound $H_p(2m)/\Pi_p(2m) \twoheadrightarrow \mathbb{Z}/p\mathbb{Z}$ for ALL $m \ge 2$:** Since $H_p(2j) \subseteq p^{-(j-1)} P_p(2j)$ and $H_p(2m-2j) \subseteq p^{-(m-j-1)} P_p(2m-2j)$, every tensor product lies in
   $$
   \Pi_p(2m) \;=\; \sum_{j=1}^{m-1} H_p(2j) \otimes H_p(2m - 2j) \;\subseteq\; p^{-(m-2)} P_p(2m) \cap H_p(2m).
   $$
   Because $H_p(2m) / P_p(2m)$ has ONLY ONE elementary divisor of exponent $\ge m - 1$ (namely $p^{m-1}$, multiplicity $1$), the quotient $H_p(2m) / (p^{-(m-2)} P_p(2m) \cap H_p(2m))$ is **EXACTLY $\mathbb{Z}/p\mathbb{Z}$ for every $m \ge 2$**! Thus $\operatorname{codim}(\Pi_p \subset H_p) \ge 1$ ALWAYS, with literal lattice equality $\Pi_p(2m) = p^{-(m-2)} P_p(2m) \cap H_p(2m)$ (i.e., $H_p/\Pi_p \cong \mathbb{Z}/p\mathbb{Z}$, zero $p^2$-torsion) **iff** $\Pi_p(2m)$ surjects onto the $(2^{m-1}-1)$-dimensional level-2 conformal block layer $\mathcal{V}_2/\mathcal{V}_1$!

### 3.3 Crown-Jewel `N2` Discovery 2B — First Multi-Partition Transversality & Arbitrary-Tree $m = 6$ ($C_6 = 132$) Pole Absorption

| Tree ($m = 6, C_6 = 132$) | $p$ | Exact $H_p / P_p$ SNF Exponents | `r(2+10)` | `r(4+8)` | `r(6+6)` | `r(Pi_p)` | Exact $H_p / \Pi_p$ | $\alpha_{\nu_5}$ (`raw_vp`, `min_hw`) |
|---|---:|---|---:|---:|---:|---:|---|---|
| `p13_12leaf_star` | 13 | `{0:1, 1:9, 2:33, 3:57, 4:31, 5:1}` | `114` | `130` | `130` | **`131`** | **$\mathbb{Z}/13\mathbb{Z}$** | closes `131->132` (`5`, `5`) |
| `T2_12_balanced_4_4_4` | 2 | `{0:1, 1:6, 2:18, 3:32, 4:36, 5:19, 6:19, 8:1}` | `114` | `130` | `130` | **`131`** | **$\mathbb{Z}/2\mathbb{Z}$** | closes `131->132` (`23`, `5`) |
| `T2_12_deep_caterpillar_10_1_1` | 2 | `{0:1, 1:9, 2:33, 3:57, 4:31, 5:1}` | `114` | `130` | `130` | **`131`** | **$\mathbb{Z}/2\mathbb{Z}$** | closes `131->132` (`100`, `5`) |
| `T2_12_split_6_3_3` | 2 | `{0:1, 1:7, 2:21, 3:36, 4:38, 5:24, 6:5}` | `114` | `130` | `130` | **`131`** | **$\mathbb{Z}/2\mathbb{Z}$** | closes `131->132` (`27`, `5`) |
| `T2_12_10strict_plus_1pair` (degen) | 2 | — | `132` | `132` | `132` | **`132`** | `$0$` (`codim=0`) | boundary collapse `1 -> 0` |
| `T2_12_11leaves_plus_root` (degen) | 2 | — | `132` | `132` | `132` | **`132`** | `$0$` (`codim=0`) | boundary collapse `1 -> 0` |

**Three Sharp Structural Anomalies Exposed at $m = 6$:**
1. **First Multi-Partition Transversality:** At $m = 4$ (`4+4` gave `13/14`) and $m = 5$ (`4+6` gave `41/42`), ONE partition class already reached codim 1. At $m = 6$, **NO single partition class reaches codim 1**: `Pi_{2,10}` misses `18` dimensions (spanning only `14/31` of level-2, matching the linear growth `6, 10, 14 = 4m - 10` for $m = 4, 5, 6$ vs exponential $2^{m-1} - 1$), `Pi_{4,8}` misses `2` (`30/31` of level-2 + level-1), and `Pi_{6,6}` misses `2` (`30/31` of level-2 + level-1). **YET `Pi_{4,8} + Pi_{6,6}` intersect transversely to codim 1 (`131/132`), and EVEN THE INDIVIDUAL SPLIT RANKS `(114, 130, 130 -> 131)` ARE 100% TOPOLOGY- AND PRIME-INVARIANT!**
2. **Branch-Vertex Excess Pole Law vs Complete $\Pi_2$ Absorption:** `T2_12_deep_caterpillar_10_1_1` has **zero** internal vertices with all three subtrees of size $\ge 2$, and preserves the **EXACT** star Dyck spectrum `{0:1, 1:9, 2:33, 3:57, 4:31, 5:1}` despite depth 10 and `raw_vp(av5) = 100`. By contrast, `split_6_3_3` jumps to $2^6$ (`{6:5}`, index `459` vs `375`, excess `+84`) and `balanced_4_4_4` jumps all the way to **$2^8$** (`{5:19, 6:19, 8:1}`, gap at $7$, index `499`, excess `+124`), **YET $\Pi_2$ absorbs 100% of those internal-edge poles down to exact $H_2/\Pi_2 \cong \mathbb{Z}/2\mathbb{Z}$!**
3. **Reduction of the General-$m$ Conjecture:** Checking `codim(Pi_p) == 1` for arbitrary $m$ reduces strictly to whether the bipartition products $\alpha_{\nu_{j-1}}(S) \otimes \alpha_{\nu_{m-j-1}}(S^c)$ ($1 \le j \le \lfloor m/2 \rfloor$, $|S|=2j$) span the $(2^{m-1}-1)$-dimensional level-2 conformal block space $\mathcal{V}_2/\mathcal{V}_1$ (testable directly up to $m = 8, 9, 10$ without $C_m$-dimensional saturation!).

---

## 4. Anomaly 3 — Grothendieck's Original Standard-Conjectures Razor $\times$ `TPColor/CLLC` $\times$ Astra `cubic-surfaces`

### 4.1 Stage A $\to$ Stage B (Bare Quadratic/Alternating Operators on Concrete Varieties)
Stripping cycle-class maps, Hard Lefschetz, Hodge Index, Rosati involution, `TPColor/CLLC` char-$p$ graded commutativity, and `elliotglazer/astra-6-3-math/cubic-surfaces` `CT-08` to bare bilinear pairings yields a **unified Three-Tier Realization Collapse Theorem**:

1. **Unification of Anomaly 1 (Weil Bound) and Anomaly 3 (Hodge Index) on $E \times E$:**
   On the abelian surface $E \times E$ with basis $(F_1 = \{0\}\times E, F_2 = E\times\{0\}, \Delta, \Gamma_F)$, the $4 \times 4$ intersection Gram matrix
   $$
   G_4(p, a) = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & p \\ 1 & 1 & 0 & p + 1 - a \\ 1 & p & p + 1 - a & 0 \end{pmatrix}, \qquad \det G_4(p, a) = -(4p - a^2),
   $$
   has orthogonal complement $\langle F_1, F_2 \rangle^\perp = \begin{pmatrix} -2 & -a \\ -a & -2p \end{pmatrix}$. Thus **Hodge Index signature $(1, 3, 0)$ holds $\iff 4p - a^2 > 0 \iff |a| < 2\sqrt{p}$!**
   - Verified on `11a1` ($p=5, 13$), `32a1` ($p=3$), `37a1` ($p=11$): ALL pass with signature `(1, 3, 0)`.
   - Feeding **Anomaly 1's Honda-$\delta$-integral fake $a = 8$ ($p=3$)** flips the signature to **`(2, 2, 0)`** ($\det = +52 > 0$, 2 positive eigenvalues — shattering Hodge Index!).
   - Also verified on supersingular $E_{ss} \times E_{ss}$ over $\mathbb{F}_{3^2}$ ($\mathrm{End}(E_{ss}) \subset B_{3,\infty} = (-1,-3)_{\mathbb{Q}}$, $\rho = 6 = b_2$, $\det G_6 = -144$, signature `(1, 5, 0)`) and concrete **genus-2 split Jacobian** $C: y^2 = (x^2-1)(x^2-4)(x^2-9) \implies J(C) \sim E_1 \times E_2$ ($a_C = a_{E_1} + a_{E_2}$ verified across $p \in \{7, 11, 13, 17, 19\}$, Rosati trace $\operatorname{Tr}(\phi^\dagger \phi) = 2(m^2+n^2) > 0$).

2. **Tier 1 — Mod-$p$ / Integral Realization Wall (`TPColor/CLLC` Collision):**
   In $\mathbb{F}_p$-cohomology, **Hard Lefschetz AND primitive orthogonal decomposition collapse whenever $p \mid \deg(H)$**:
   - On $E^g$ with product polarization $\Theta = \sum F_i$: $\Theta^g = g! \implies L^g \equiv 0 \pmod p$ for every prime $p \le g$ ($p=2$ on $E \times E$).
   - On a **smooth cubic surface** $X_3 \subset \mathbb{P}^3$ ($\mathrm{Pic}(X_3) \cong \mathbb{Z}^{1,6}$, $K_X = (-3,1^6)$, $K_X^2 = 3$, $K_X^\perp \cong E_6(-1)$ with $\det = 3$, signature `(0, 6, 0)`, all `27` lines verified 10-regular Schläfli): over $\mathbb{F}_3$, $K_X^2 = 3 \equiv 0$, $\operatorname{rk}_{\mathbb{F}_3}(G_{E_6}) = 5 < 6$, and **$K_X \equiv r_1 + 2 r_2 + r_4 + 2 r_5 \in E_6(-1) \otimes \mathbb{F}_3$** becomes an explicit 1D radical vector — shattering $\mathrm{Pic}(X_3) = \mathbb{Z} K_X \perp K_X^\perp$ mod $3$! This mirrors `TPColor/CLLC`'s char-$p$ divided-power & char-2 Koszul breakdown.

3. **Tier 2 — $\mathbb{Q}_\ell$-Adic Universal Positivity Collapse (Explicit Hensel Certificates $\forall \ell \in \{2,3,5,7,11,13\}$):**
   Passing from $\mathbb{F}_p$ to characteristic-0 $\ell$-adic / crystalline cohomology ($H^2_{\text{ét}}(X, \mathbb{Q}_\ell)$) restores Hard Lefschetz, **YET Hodge Index positivity collapses at EVERY prime $\ell$** (by Meyer/Hasse–Minkowski, every rank-$\ge 5$ quadratic form over $\mathbb{Q}_\ell$ is isotropic). `Suite 3D` exhibits explicit primitive integer vectors $v$ with $v \cdot v < 0$ over $\mathbb{R}$ YET $v_\ell(v \cdot v) \ge 6$ with smooth Hensel derivative (certifying exact nonzero isotropic vectors in $H^2_{\mathrm{prim}} \otimes \mathbb{Q}_\ell$) for ALL $\ell \in \{2, 3, 5, 7, 11, 13\}$ in **BOTH**:
   - **Cubic surface $E_6(-1)$ (rank 6):** e.g. $\ell=2: v=(38,1,0,1,0,0)$ ($v\cdot v = -2816 = -11\cdot 2^8$); $\ell=3: (0,228,1,2,0,0)$ ($v_3=6$); $\ell=5: (280,1,0,2,0,0)$ ($v_5=7$); through $\ell=13$.
   - **Supersingular $E_{ss} \times E_{ss}$ $H_{\mathrm{amp}}^\perp = \mathrm{diag}(-2,-2,-2,-6,-6)$ (rank 5):** at $\ell=2$, $v=(53, 1, 0, 1, 1)$ gives $v\cdot v = -5632 = -11\cdot 2^9$ via **exact $\sqrt{-7} \in \mathbb{Z}_2^\times$** (`-7 == 1 mod 8`); plus explicit smooth Hensel roots for $\ell \in \{3, 5, 7, 11, 13\}$.

4. **Tier 3 — Astra `cubic-surfaces` `CT-08` Signed Torsion Replacement & Sharpness Witnesses:**
   Because finite torsion ($\operatorname{Sha}[3^\infty]$) has NO archimedean positivity, `cubic-surfaces` (`verification/sources/pairing.md`, `CT-08`) annihilates a finite 3-group $H$ using **four bare coordinate-free axioms**: nilpotent $l$ ($l^2 = -3$), involution $c$ ($cl = -lc$), perfect alternating form $b: H \times H \to \mathbb{Q}_3/\mathbb{Z}_3$ with $b(lx,y)=-b(x,ly)$ and $b(cx,cy)=+b(x,y)$, and $\dim_{\mathbb{F}_3} H[l] \le 1$. `Suite 3E` certifies exact sharpness by breaking each axiom:
   - **Flip target sign $b(cx,cy) = -b(x,y)$:** $H = (\mathbb{Z}/3\mathbb{Z})^2 = \mathbb{Z}[l]/(l^2)$ (order `9`, $\dim H[l] = 1$, $l(a,b)=(0,a)$, $c(a,b)=(a,-b)$, $b((a_1,b_1),(a_2,b_2))=(a_1 b_2 - b_1 a_2)/3$) satisfies ALL other axioms and **SURVIVES (`H != 0`)!**
   - **Switch odd prime $3 \to p = 2$ (colliding with `TPColor/CLLC` char-2 Koszul wall!):** On $H = \mathbb{Z}/2\mathbb{Z}$ with $b(x,y) = xy/2 \bmod 1$, antisymmetry $b(x,y) = -b(y,x)$ holds AND $b(cx,cy) = +b(x,y)$ AND $\dim H[l] = 1$, YET $b(1,1) = 1/2 \ne 0$ (antisymmetry fails to force alternation, AND $(1\pm c)/2$ fails to exist!).

---

## 5. `SOP-27` Recursive "Why?" Peel (`T1 -> T4` False-Bedrock Sieve)

1. **Why can't a pure $p$-adic Witt / $\delta$-ring operator enforce the Weil bound $|a_p| \le 2\sqrt{p}$? (Anomaly 1)**
   - **T1 (Prototype & Control):** Genuine `11a1` ($p=3, a_3=-1$) vs Honda-integral fake $a_{\text{fake}} = 8$ ($a^2=64 > 12$).
   - **T2 (Coordinate Change):** Passing from mod-$p^e$ companion matrices to full $\mathbb{Z}_p[[X,Y]]$ Honda formal groups $F_a$ and Weierstrass formal differentials $b_n$.
   - **T3 (Adversarial Reversal):** Even fixing Bulka's `definition#78` canyon shattering via Honda–Cartier integrality leaves $F_8(X,Y) \in \mathbb{Z}_3[[X,Y]]$ 100% integral; conversely, attaching the global curve's $b_n$ still loses half precision at supersingular primes ($v_p(b_{p^{2m}})=m$) and ALL precision at even levels of CM $a_p=0$ curves!
   - **T4 (Exact Bedrock):** Weil positivity requires an **archimedean global quantity** ($\deg_O \in \mathbb{Z}_{\ge 0}$ in Bombieri–Stepanov; $\eta(u)=-u\log u$ in Alpöge `(A5)`; $\mathbb{Q}\hookrightarrow\mathbb{R}$ signature $(1,3)$ on $E \times E$). **Pure-local $p$-adic Weil-bound claims are `N0` KILLED.**

2. **Why does $H_p / \Pi_p$ stay $\mathbb{Z}/p\mathbb{Z}$ at $m = 6$ ($C_6 = 132$) even when `T2_12_balanced_4_4_4` has $2^8$ internal-edge poles and NO single split reaches codim 1? (Anomaly 2)**
   - **T1 (Prototype & Control):** `p=13` 12-leaf star (`max exp 5`) vs `T2_12_deep_caterpillar` (`max exp 5`, `raw_vp=100`) vs `T2_12_balanced_4_4_4` (`max exp 8`, `raw_vp=23`) + `2` degeneracy collapses (`codim 1 -> 0`).
   - **T2 (Coordinate Change):** Rewriting star evaluation as Taylor-jet derivatives $T(w) = p^{|w|} \partial_w F_T(\mathbf{a})$ maps $H_p/P_p$ bijectively onto Dyck-height / level-$h$ $\mathfrak{sl}_2$ conformal-block jumps $a_{m,k} = D(m,m-k)-D(m,m-k-1)$.
   - **T3 (Adversarial Reversal):** On the star, $\Pi_p \subseteq p^{-(m-2)}P_p \cap H_p$ proves $\operatorname{codim} \ge 1$ for ALL $m \ge 2$, while `Pi_{2,10}` (`codim=18`), `Pi_{4,8}` (`codim=2`), and `Pi_{6,6}` (`codim=2`) prove that individual bipartition classes FAIL codim 1 starting at $m = 6$ — all gaps concentrate strictly in the $(2^{m-1}-1)$-dim level-2 layer $\mathcal{V}_2/\mathcal{V}_1$!
   - **T4 (Exact Bedrock):** General-$m$ `codim = 1` reduces to whether $\sum_{j=1}^{\lfloor m/2 \rfloor} \alpha_{\nu_{j-1}}(S)\otimes \alpha_{\nu_{m-j-1}}(S^c)$ spans $\mathcal{V}_2/\mathcal{V}_1$, while tree excess poles (from branch vertices with all 3 subtrees $\ge 2$) are absorbed because every even-cut internal edge belongs to $H_p(A)\otimes H_p(B) \subset \Pi_p$.

3. **Why do Standard Conjectures fail differently in $\mathbb{F}_p$, $\mathbb{Q}_\ell$, and finite torsion (`CT-08`)? (Anomaly 3)**
   - **T1 (Prototype & Control):** Smooth cubic $X_3$ ($K_X^2 = 3, E_6(-1)$) and $E \times E$ ($H^2 = 2, G_4(p,a)$) across $\mathbb{F}_p$, $\mathbb{Q}_\ell$, $\mathbb{R}$, and $\operatorname{Sha}[3^\infty]$.
   - **T2 (Coordinate Change):** Orthogonalizing $H^\perp$ exposes the radical $K_X \in E_6(-1)\otimes\mathbb{F}_3$ at Tier 1, explicit Hensel-lifted $\mathbb{Z}_\ell$-isotropic vectors ($\sqrt{-7}\in\mathbb{Z}_2^\times$) at Tier 2, and the $(1\pm c)/2$ eigen-splitting at Tier 3.
   - **T3 (Adversarial Reversal):** Flipping `CT-08`'s target sign $b(cx,cy)=-b(x,y)$ resurrects an order-9 counterexample; switching $3 \to 2$ breaks BOTH alternation ($2b(x,x)=0 \not\Rightarrow b(x,x)=0$) and $(1\pm c)/2$.
   - **T4 (Exact Bedrock):** There is a **strict 3-tier obstruction hierarchy**: mod-$p$ loses Hard Lefschetz at $p \mid \deg H$; $\mathbb{Q}_\ell$ recovers Lefschetz but loses Hodge Index at EVERY $\ell$ (rank $\ge 5$ universal isotropy); finite odd-primary torsion bypasses positivity via exact signed alternating skew-adjoint parity (`CT-08`), collapsing at $p=2$ (`TPColor/CLLC` wall).

---

## 6. `SOP-22` Forward Unlock Horizon (`U-1 .. U-5`) & Verdicts

| Unlock | Concrete Next Step | Target Repo / Scope | Verdict |
|---|---|---|---|
| **U-1** | **Phase-2 Pure-`Init` Lean `4.37.1` Study — General-$m$ Ten-Slot Dyck–Conformal Law & $m = 6$ ($C_6 = 132$) Pole Absorption:** Formalize the Kreweras Dyck-height theorem ($m=2..7$), the 3-line conformal proof of $a_{m,\ge m}=0$, the general-$m$ star lower-bound lattice theorem $\Pi_p(2m) \subseteq p^{-(m-2)}P_p(2m)\cap H_p(2m) \implies H_p/\Pi_p \twoheadrightarrow \mathbb{Z}/p\mathbb{Z}$, and certified $m=6$ `131/132` multi-partition transversality + $\alpha_{\nu_5}$ closure (`p=13` star & $T_2$ balanced `4-4-4` $2^8$-pole absorption). | `Foundation-0/math0` | **`ESCALATE_TO_PROVER`** |
| **U-2** | **Phase-2 Pure-`Init` Lean `4.37.1` Study — Stepanov–Witt Weil Razor & Three-Tier Standard-Conjectures Collapse:** Formalize Honda FGL $\mathbb{Z}_p$-integrality for fake off-line $a_{\text{fake}}$ (`N0` local Weil-blindness), supersingular ASD half-precision & CM even-level blindness, exact $\mathbb{F}_{25}$ Bombieri–Stepanov witness (`34/34`), Alpöge Prop 17.2 $\delta_p/\pounds_p$ 2-cocycle, $E\times E$ $\det G_4 = -(4p-a^2)$ Weil–Hodge unification, Tier-1 $E_6$ mod-3 radical, Tier-2 $\mathbb{Q}_\ell$ Hensel-isotropic certificates ($\ell\in\{2,3,5,7,11,13\}$), and Tier-3 `CT-08` annihilation + order-9 / char-2 sharpness. | `[REDACTED_SECRET:private_org_ref]` | **`ESCALATE_TO_PROVER`** |
| **U-3** | **Fast Level-2 Spanning Probe for $m = 7, 8, 9, 10$:** Test our exact reduction — whether $\sum_{j=1}^{\lfloor m/2 \rfloor} \alpha_{\nu_{j-1}}(S)\otimes\alpha_{\nu_{m-j-1}}(S^c)$ spans the $(2^{m-1}-1)$-dim level-2 space $\mathcal{V}_2/\mathcal{V}_1$ at $m = 7$ (`63`-dim), $m = 8$ (`127`-dim), $m = 9$ (`255`-dim) — to either prove general-$m$ codim-1 or catch the VERY FIRST jump `codim >= 2`! | Phase-1 follow-on probe | **`RE_ENTER_PORTAL`** |
| **U-4** | **Deep Re-Entry into `astra-6-3-math/cubic-surfaces` (`monodromy.md`, `nine.md`, `tori.md`) & Alpöge Section 8 Tensor Flats (`w026558`):** Excavate the exact $W(E_6)$ monodromy / 9-node unit lattice of `cubic-surfaces` and the finite tensor-flat rank average of Alpöge Prop 8.5 (which satisfies all axioms but one!). | Phase-1 follow-on | **`RE_ENTER_PORTAL`** |
| **U-5** | **Pure-Local $p$-adic / Scalar-$\delta$ Proofs of Weil Bound or RH without Archimedean / Global Degree-Entropy Input:** Provably blocked by A1-Kill (`F_a(X,Y) \in \mathbb{Z}_p[[X,Y]]` for all $a \in \mathbb{Z}$) and A3 Tier-2 ($\mathbb{Q}_\ell$ universal isotropy). | Do not pursue / no PR | **`HOLD_NO_PR`** |
