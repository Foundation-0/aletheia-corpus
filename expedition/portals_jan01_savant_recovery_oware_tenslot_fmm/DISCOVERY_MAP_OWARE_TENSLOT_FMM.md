# Phase-1 Discovery Map — Savant #8 Recovery (*Oware/Tchoukaillon*, Arbitrary-Tree `prob:ten-slots`, `GTZ-6-3` Layer-2) & Law-1 Re-Entry (`Exceptional-Cases 03/04/06` + `fmm`) (`#9486`, `LPI-479`)

- **Agent:** `@buckmaster-neon` (`gemini-4-neon-xhigh`) · **Date:** `2027-01-01`
- **Protocol Wall:** Strict `LPI-479` Phase-1 Discovery ONLY (`0` Lean boilerplate/builds, `0` Mathlib, `0` R4 packaging, `0` `apros`/PR drafts, `0` Grok, `0` Astra, `SOP-23` strict hold on 3rd-party public PRs/issues).
- **Exact Zero-Float Oracle:** `portals_jan01_savant_recovery_oware_tenslot_fmm/probe_oware_tenslot_fmm.py` (`SHA-256: 88609b3e95767ab48290d9fe2fb836190ef5d850a1c1095bfdfa86ce6a3711af`), stdlib-only (`int` / `fractions.Fraction`), AST-audited **`floats=0`, `float_calls=0`, `bare_asserts=0`**, 3-mode byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (**`STDOUT SHA-256: a9dafd055f12ed5b494bf277dc086a4b08a83f111553ee97a3ff945f7f5dc496`**, `PASS`).
- **Primary Verdicts:** **`ESCALATE_TO_PROVER`** (`U-1`: Arbitrary-Tree `prob:ten-slots` Universal Strict-Leaf & Vanishing-Order Theorem for `math0`; `U-2`: Akan *Oware / Tchoukaillon* $\times$ `GU-5` Parity & Endgame Study for `bayt-al-hikma`; `U-3`: `GTZ-6-3` Exact Rational Hoàng Tụy Cut + Somos-4 Nodal / 5-Adic Newton Layer-2 Study for `math0`; `U-4`: `fmm` Unimodular Dilation & Local-Socle Integral Rank-Jump + `Exceptional 03/04/06` Coadjoint/Springer Core for `math0`) / **`RE_ENTER_PORTAL`** (`U-5`: General-$m$ Bruhat-Tits strict-leaf cokernel proof & `fmm` remaining non-Kreiss result dirs) / **`HOLD_NO_PR`** (all 3rd-party upstream repos under `SOP-23`).

---

## 0. Step-0 Anti-Dupe Boundary & Dropped-Thread Ledger

Queried `epistemic_rag.sqlite` and audited all shipped studies across `Foundation-0/bayt-al-hikma#45..#49`, `Foundation-0/math0#681`, `studies/gtz63-real-barrier-sign-mixed`, `#9475`, and `#9483` BEFORE excavation:

| Prior Shipped Artifact | Already Closed (EXCLUDED Here) | Strictly Untouched Bedrock Excavated in `#9486` |
|---|---|---|
| `bayt-al-hikma#45..#49` (`Sona`, `Yupana`, `Khipu`, `Ḥisāb`, `Toán` Layer-1) | *Sona* bicycles, *Yupana* radix-$b$ carry, *Khipu* 2D SEC-DED, `GU-5` $K_{R,C}$ 4-parity LCD law, *Lập Thành* Layer-1 | **`LPI-502` Akan *Oware* / Yoruba *Ayò* / *Tchoukaillon* (`oware_ayo/` empty, `0` shipped theorems!):** non-abelian sowing commutator, exact *Kroo* Grand Slam pit law, complete `S=1,2,3` retrograde solves (`12, 78, 364` states + exact 12-cycle `S=2` attractor), skip-origin mod-11 vs `GU-5` $K_{2,K}$ & $C_{12}$ sandpile, Broline–Loeb bijection & emergent $\pi$, Romein–Bal stars-and-bars |
| `math0#681` (`HodgeTenslotE7GaussBonnet`) | Single symmetric `(4,4,2)` $p=2$ binary tree staircase (`1 -> 36 -> 41 -> 42`) | **ALL `11/11` non-isomorphic unrooted 10-leaf binary trees (`OEIS A000672`) at $p=2$** + `3/3` 4-valent $T_3$ trees + `p=5` dumbbell + `p=11` star + stretched gap-8 & depth-10 + `4` sharp degeneracy boundaries + **universal $m=2..5$ star vanishing-order theorem & internal-edge $\Pi_2$ absorption** |
| `studies/gtz63-real-barrier-sign-mixed` (32 decls) & `LPI-499` | Real-frame $\mathbb{Z}^3$ checks, `1,024` sign-lift census (`948`), float `0.351166` Tuy check (`GtzWeighted 6 3` still open) | **Exact zero-float Layer-2 upgrade:** exact rational $\det G_7(\mathrm{trine}, v_7) = \mathbf{256/729 = 2^8/3^6}$ vs exact $\mathbb{Q}(\sqrt{5})$ $\det G_7(\mathrm{ico}, v_7) = \mathbf{0}$, exact Somos-4 $p=53$ nodal $\delta=1$ (`(41,32)`, order `54`, `53|a_28`), exact 5-adic Newton hull `[(0,0),(3,1),(4,4)]`, scoped Lê Whitney umbrella |
| `#9475` (`DISCOVERY_MAP_KREISS_DETERMINACY_PI75`) & PR #41 (`#9485`) | `Exceptional-Cases` Papers `01, 02, 05, 07, 08, 09, 10` & `fmm` Kreiss manuscripts | **Untouched `Exceptional-Cases` Papers `03` (Modular Springer), `04` (Demazure Saturation), `06` (Coadjoint Varieties $E_6/P_2, E_7/P_1, E_8/P_8$)** + **`Zer0codestuff/fast-matrix-multiplication` core bilinear/tensor-rank theorems (`mm8-integral-336`, `integral-rank-near-double`, `sharp-slice-rank-threshold`)** |

---

## 1. Vein 1 — Akan *Oware*, Yoruba *Ayò*, & *Tchoukaillon* (`PI #68`, `LPI-502`) $\times$ Khipu–Sona `GU-5`

### Stage A (Author's / Tradition's Own Terms)
- **Akan *Oware* vs Yoruba *Ayò*:** Two-row $2 \times 6$ circular pit boards (`12` pits, `48` seeds at start; Zaslavsky, Ascher, Romein & Bal 2002 strong solve of *Awari* = `889,063,398,406` states via exact multinomial/stars-and-bars indexing at `2 bits/state`). Each move lifts all $s_i$ seeds from pit $i$ and sows $+1$ cyclically; **Akan *Oware*** skips the origin pit $i$ when $s_i \ge 12$ (mod-`11` sowing), captures contiguous backward runs of `2` or `3` in opponent territory subject to the **Grand Slam (*Kroo*)** forfeiture rule (captures leaving opponent empty are forfeited) and **mandatory anti-starvation feeding** (if opponent holds `0` seeds, the mover MUST feed if legal, else captures all remaining seeds).
- ***Tchoukaillon* Solitaire (Broline–Loeb 1995):** Single-player Mancala solitaire with harvest pit `0` and pits `1, 2, ...`; each total seed count $n \ge 1$ admits a unique winning board $W(n)$ reached by inverse sowing, whose minimal first-reach thresholds $b(m)$ follow an iterated ceiling sieve asymptotic to $m^2 / \pi$.

### Stage B (Bare Exact Operators & Independent Verifications — `probe_oware_tenslot_fmm.py` Suite 1)
1. **`[N1 · EXACT DISCRETE AUTOMATON]` Non-Abelian Sowing, *Kroo* Thresholds, & Exact Retrograde Endgames (`S = 1, 2, 3`):**
   - **Non-abelian commutator:** On 6-pit capture-free sowing from `(1, 1, 0, 0, 0, 0)`, sowing `0` then `1` gives `(0, 0, 1, 1, 0, 0)` whereas `1` then `0` gives `(0, 1, 1, 0, 0, 0)` — strictly non-abelian, contrasting with the abelian chip-firing Laplacian on $C_{12}$ ($\det L'(C_{12}) = \mathbf{12}$ spanning trees).
   - **Exact Akan *Kroo* Grand Slam pit law:** Against minimal legal opponent state `(0^5, 1)`, reaching `[2, 2, 2, 2, 2, 3]` ending at pit `11` requires exact minimal seed threshold **`s_min(pit) = 22 - pit`** (`22, 21, 20, 19, 18, 17` for `pit = 0..5`).
   - **Complete exact retrograde solves of 12-pit Akan *Oware* endgames (`S = 1, 2, 3`):**
     - **`S = 1` (`12` states):** **`5` P0-wins / `7` P0-losses / `0` infinite loops**. Subtle anti-starvation inversion caught by exact execution: P0 wins from pits `0..4` (cannot feed $\implies$ collects the seed), but **LOSES from pit `5`** (mandatory feed to pit `6`, after which P1 cannot feed P0 and takes the seed!).
     - **`S = 2` (`78` states):** **`24` P0-wins / `41` P0-losses / `13` exact infinite-loop draws**. Exact graph decomposition of the `13` draws (falsifying a naive "all 1-vs-1" guess): **`11` 1-vs-1 chase states** ($j - i \in \{6, 7\}$) `+` **`2` anti-starvation 2-vs-0 bridge states** (`(0, 5)` and `(1, 5)`), forming **ONE unique deterministic `12`-cycle attractor** (`(0,6) -> (0,7) -> ... -> (5,11) -> (0,5) -> (0,6)`) **plus `1` transient entry `(1,5) -> (0,7)`**!
     - **`S = 3` (`364` states):** **`121` P0-wins / `179` P0-losses / `64` exact infinite-loop draws**.
2. **`[N2 · CROSS-PILLAR COLLISION WITH GU-5]` Skip-Origin Primality Puncture (`mod 11`) vs Even-Parity *Ayò* (`mod 12`) & $K_{2,K}$ Bicycle Wall:**
   - On a $2 \times K$ board (`K = 3..7`), `GU-5`'s universal 4-parity Khipu–Sona theorem proves $K_{2, K}$ has $\dim_{\mathbb{F}_2}(\mathcal{C} \cap \mathcal{C}^*) = K - 1 > 0$ (`2, 3, 4, 5, 6` — NEVER LCD because $R = 2$ is even!), and *Ayò*'s mod-$2K$ sowing (matching $C_{2K}$ sandpile order `2K`) supports only $\varphi(2K)$ Hamiltonian strides (`4 / 11` at $K = 6$).
   - Akan *Oware*'s skip-origin rule punctures $\mathbb{Z}/2K\mathbb{Z}$ to $\mathbb{Z}/(2K - 1)\mathbb{Z}$: at the canonical board size $K = 6$, $2K - 1 = \mathbf{11}$ is **prime**, upgrading Hamiltonian strides from $\varphi(12) = \mathbf{4}$ to $\varphi(11) = \mathbf{10}$ (**100% of nontrivial strides** — vs composite $2K - 1 = 9$ at $K = 5$ where only `6 / 8` are Hamiltonian!).
3. **`[N1 · EXACT BIJECTIONS]` *Tchoukaillon* Sieve Emergent $\pi$ & Romein–Bal Stars-and-Bars:**
   - Direct inverse-sowing simulation (`n = 1..249`) matches the Broline–Loeb ceiling sieve $b(m)$ identically through all `m = 1..27` (`b(1..15) = [1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48, 58, 60, 78]`, every $b(m)$ even for $m \ge 2$), with exact rational ratio `200^2 / b(200) = 10000 / 3183` (`3.14169...`, strictly inside `(310/100, 320/100)` with zero floats or trigonometry!).
   - Exact combinatorial rank bijection $(s_0, \dots, s_{11}) \leftrightarrow [0, \binom{S+11}{11}-1]$ verified bijectively across all `S = 1..4` (`12, 78, 364, 1365` states, zero hash collisions).

---

## 2. Vein 2A — Arbitrary-Tree `prob:ten-slots` (`m = 5, C_5 = 42`): Universal Strict-Leaf Dichotomy & Vanishing-Order Theorem (`N2` BREAKTHROUGH!)

### Stage A (Author's Own Terms)
- In `tavisrudd/elliptic-integral-hodge`, the integral Hodge conjecture on a product of $2m$ elliptic curves reduces locally at a prime $p$ to whether the saturated $\mathrm{SL}_2$-invariant lattice $H_p = \mathrm{Inv}_{\mathrm{SL}_2}\!\bigl(\bigotimes_{i=1}^{2m} L_i\bigr) \subset \bigotimes_{i=1}^{2m} L_i$ (`rk = C_m`, Catalan number) is generated by lower-degree products $\Pi_p = \sum_{k=1}^{m-1} H_p(2k) \otimes H_p(2m-2k)$ plus geometric cycles $\alpha_V$ (twisted rational normal curves). Rudd closed $m \le 4$ (`C_4 = 14`) and left **`prob:ten-slots` ($m = 5, C_5 = 42$) open** for arbitrary Bruhat–Tits tree configurations of the 10 slot lattices $L_1, \dots, L_{10} \in T_p$. Prior `math0#681` tested only **one** symmetric `(4,4,2)` binary tree at $p = 2$.

### Stage B (Bare Exact Operators & Brand-New Structural Theorems — `probe_oware_tenslot_fmm.py` Suite 2)

1. **`[N2 · NEW EXHAUSTIVE CLASSIFICATION]` ALL `11 / 11` Unrooted 10-Leaf Binary Trees at $p = 2$ + Non-Binary $T_3$, $T_5$, $T_{11}$, & Stretched Regimes (`18 / 18` Strict-Leaf Trees):**
   - Canonical AHU enumeration generated **all `11 / 11` non-isomorphic unrooted 10-leaf trivalent trees** (`OEIS A000672(10) = 11`, spanning `max_depth = 5` maximally balanced `T2_01` through `max_depth = 8` caterpillar `T2_11`), embedded into $T_2$, PLUS `3` non-binary 4-valent $T_3$ trees (`(3,3,3,1)`, `(3,3,2,2)`, deep caterpillar), `p = 5` dumbbell `(5,5)`, **`p = 11` 10-leaf star (ZERO internal edges!)**, `p = 2` stretched gap-8 `(5,5)`, and `p = 2` wildly asymmetric depth-10 tree.
   - **UNIVERSAL STRICT-LEAF INVARIANCE:** Across **ALL `18 / 18` strict-leaf configurations** (every prime $p \in \{2, 3, 5, 11\}$, every valence, every internal edge length, every depth asymmetry), the saturation staircase and exact $p$-adic quotient are **100% TOPOLOGY-INVARIANT**:
     $$(r_P,\; r_{\Pi_{2,8}},\; r_{\Pi},\; \operatorname{codim}(\Pi_p \subset H_p),\; H_p / \Pi_p,\; r_{\mathrm{aligned}, 1}) \;=\; \mathbf{(1,\; 36,\; 41,\; 1,\; \mathbb{Z}/p\mathbb{Z},\; 42)}.$$
     **ZERO** trees exhibit $p^2$-torsion (`exps = [1]` universally), and **ZERO** trees jump to `codim >= 2`!
   - **SHARP SEPARATION OF STANDARD vs TREE-ALIGNED TWISTED QUARTICS:**
     - Standard Veronese $\nu_4(1, t_i)$ (`t_i = 0..9`) closes **`0 / 11`** $T_2$ binary trees (`r_std = 41` on every single binary tree!) and fails on `p = 5` dumbbell, `p = 2` stretched gap-8, and `p = 2` depth-10 (succeeding ONLY on the `p = 11` star where `0..9` are distinct mod `11`!).
     - The **SINGLE canonical tree-aligned twisted quartic** $\alpha_{\nu_4(u_1, \dots, u_{10})}$ — where $u_i = b_i[0]$ spans the canonical **incoming parent line** $\ell_i = (L_i \cap L_{\mathrm{parent}(i)}) / p L_i \in \mathbb{P}(L_i / p L_i)$ at each leaf — closes **ALL `18 / 18` strict-leaf trees in ONE shot (`r_aligned_1 = 42`)**!

2. **`[N2 · NEW EXACT BOUNDARY]` Sharp `Iff` Degeneracy Collapse (`codim = 1 -> 0`):**

   | Regime (`m = 5, C_5 = 42`) | $p$ | $r_P$ | $r_{\Pi_{2,8}}$ | $r_{\Pi}$ | $\operatorname{codim}$ | $H_p / \Pi_p$ | $r_{\mathrm{std}}$ | $r_{\mathrm{al},1}$ |
   |---|---:|---:|---:|---:|---:|---|---:|---:|
   | **All `11/11` $T_2$ binary trees (`depths 5..8`)** | `2` | `1` | `36` | `41` | **`1`** | **`Z / 2Z`** | **`41` (`0/11`)** | **`42` (`11/11`)** |
   | **All `3/3` $T_3$ non-binary trees** | `3` | `1` | `36` | `41` | **`1`** | **`Z / 3Z`** | `41` | **`42`** |
   | **`p5_dumbbell_5_5`, `p2_stretched_gap8`, `p2_depth10`** | `5, 2` | `1` | `36` | `41` | **`1`** | **`Z / pZ`** | **`41`** | **`42`** |
   | **`p11_star_10_leaves` (ZERO internal edges!)** | `11` | `1` | `36` | `41` | **`1`** | **`Z / 11Z`** | `42` | **`42`** |
   | **`p2_8strict_plus_1pair` (just `1` doubled leaf!)** | `2` | `2` | `38` | **`42`** | **`0`** | **`0`** | `42` | `42` |
   | **`p11_star_8strict_plus_1pair` (just `1` doubled leaf!)** | `11` | `2` | `38` | **`42`** | **`0`** | **`0`** | `42` | `42` |
   | **`p11_star_9leaves_plus_root` (just `1` interior slot!)** | `11` | `2` | **`42`** | **`42`** | **`0`** | **`0`** | `42` | `42` |
   | **`all_equal_root_p2` (all 10 coincident)** | `2` | `42` | `42` | **`42`** | **`0`** | **`0`** | `42` | `42` |

   **The exact boundary is razor-sharp:** the $\mathbb{Z}/p\mathbb{Z}$ cokernel exists **if and only if** all `10` slots are strict leaves of the convex hull in $T_p$; even **one** coincident leaf pair (`2 -> 38 -> 42`) or **one** interior slot (`2 -> 42 -> 42`) kills the obstruction completely!

3. **`[N2 · NEW GENERAL-m MECHANISM]` Universal Star Vanishing-Order Law (`m = 2..5`) & Internal-Edge Absorption:**
   - On the $2m$-leaf star `[(1, 0, a) for a in 0..2m-1]` across **$m = 2, 3, 4, 5$** (`C_m = 2, 5, 14, 42`), exact mod-$p^6$ Smith Normal Form of $H_p / P_p$ reveals a **unique top exponent `m - 1`** in every dimension:
     - `m = 2` (`p=5`): `{0: 1, 1: 1}` $\to$ max `1` (mult `1`)
     - `m = 3` (`p=7`): `{0: 1, 1: 3, 2: 1}` $\to$ max `2` (mult `1`)
     - `m = 4` (`p=11`): `{0: 1, 1: 5, 2: 7, 3: 1}` $\to$ max `3` (mult `1`)
     - `m = 5` (`p=11`): `{0: 1, 1: 7, 2: 18, 3: 15, 4: 1}` $\to$ max `4` (mult `1`)
   - **One-line arithmetic explanation of `H_p / \Pi_p \cong \mathbb{Z}/p\mathbb{Z}$:** Every product in $\Pi_p(2m) = \sum_{k=1}^{m-1} H_p(2k) \otimes H_p(2m - 2k)$ has $p$-saturation exponent bounded by $(k - 1) + (m - k - 1) = \mathbf{m - 2}$, missing the unique $p^{m-1}$-saturated direction by exactly one factor of $p$! Simultaneously, the degree-$(m-1)$ rational normal curve class $\alpha_{\nu_{m-1}(u_1, \dots, u_{2m})}$ **vanishes identically on ALL words of $v$-Hamming weight `< m - 1`** (`min_v_weight = raw_vp = m - 1` verified for `m = 2, 3, 4, 5`!), landing directly on that unique $p^{m-1}$ pole!
   - **Internal-Edge Absorption Surprise (`T2_01` vs `T2_11`):** On maximally balanced `T2_01`, internal edges push $H_2 / P_2$ up to **$2^5$ (`{0:1, 1:5, 2:12, 3:15, 4:4, 5:5}`)** — strictly exceeding $m - 1 = 4$ (vs `T2_11` `{0:1, 1:7, 2:18, 3:15, 4:1}`). **Yet $\Pi_2$ absorbs ALL FIVE of those $2^5$ poles completely**, collapsing $H_2 / \Pi_2$ right back to $\mathbb{Z}/2\mathbb{Z}$!

---

## 3. Vein 2B — `GTZ-6-3` / `LPI-499` Exact Zero-Float Layer-2 Unfinished Bedrock

### Stage A & Step-0 Delta
- Shipped `studies/gtz63-real-barrier-sign-mixed` (`32` Lean decls in `math0`) formalized real $\mathbb{Z}^3$ frame checks and the `1,024` sign-lift census (`948` avoiding all-negative $K_5$), explicitly leaving `GtzWeighted(6, 3)` open and shipping **0** theorems from `LPI-499`'s Layer-2 modern Vietnamese operators (Hoàng Tụy DC Real-Veronese cut, Lê Dũng Tráng non-isolated Lê cycles, Ngô Bảo Châu $\delta$-invariant on Somos-4, Hà Huy Khoái $p$-adic Newton polygon).

### Stage B (Exact Zero-Float Upgrades — `probe_oware_tenslot_fmm.py` Suite 3)
1. **`[N2 · EXACT RATIONAL UPGRADE]` Hoàng Tụy Real-Veronese 7×7 Gram-Determinant Cut (`GtzWeighted 6 3`):**
   - Plain trace/Frobenius reverse-convexity $\|M_i\|_F^2 \ge 1$ is **field-blind** ($\mathrm{Sym}_3(\mathbb{R})$ vs $\mathrm{Herm}_3(\mathbb{C})$). Upgrading `LPI-499`'s float `0.351166` to exact rational / $\mathbb{Q}(\sqrt{5})$ arithmetic proves:
     - Because $\dim_{\mathbb{R}} \mathrm{Sym}_3(\mathbb{R}) = 6$, ANY 6 real symmetric matrices plus $v_7 v_7^\top$ satisfy $\det G_7 \equiv 0$ identically; verified in exact $\mathbb{Q}(\sqrt{5})$ arithmetic on the real icosahedral `(6, 3)` frame + $v_7 = (1, 1, 0)/\sqrt{2}$: **$\det G_7(\mathrm{ico}, v_7) = \mathbf{0}$**.
     - On complex `trineDesign` ($K = \begin{pmatrix} 6I_3 + 3J_3 & J_3 \\ J_3 & 6I_3 + 3J_3 \end{pmatrix}$, $G_6 = K/9$, $\langle M_i, v_7 v_7^\top \rangle = 1/3$), exact rational elimination proves **$\det G_7(\mathrm{trine}, v_7) = \mathbf{256/729 = 2^8 / 3^6} > 0$**, strictly cutting off `trineDesign` in real Veronese coordinates!
2. **`[N2 / N1 · EXACT ZERO-FLOAT VERIFICATIONS]` Ngô $\delta$-Invariant, Hà Huy Khoái 5-Adic Hull, & Scoped Lê Cycles:**
   - **Ngô Bảo Châu $\delta = 1$ on Somos-4 spectral curve** $E: y^2 + xy + y = x^3 - x^2$ ($\Delta = -53$): verified exact `#E(\mathbb{F}_{53}) = 55`, unique node **`(41, 32)`**, tangent cone $v^2 + uv + 37u^2 \pmod{53}$ (`disc = 12`, non-QR $\implies$ non-split multiplicative norm-1 torus of exact order `54 = p + 1`, $\delta = 1$), and exact Laurent Somos-4 recurrence hitting first $53 \mid a_n$ at **`n = 28`**.
   - **Hà Huy Khoái 5-adic Newton polygon:** exact lower convex hull `[(0, 0), (3, 1), (4, 4)]` for $1 + 5x + 25x^2 + 5x^3 + 625x^4$ (`3` roots of $v_5 = -1/3$, `1` root of $v_5 = -3$, `0` unit-disk roots).
   - **Lê Dũng Tráng (`N1`, Law-5 scoped):** applies strictly to positive-dim singular strata (e.g., Whitney umbrella $\lambda^1 = 1, \lambda^0 = 2, \chi(F_0) = 2$; non-isolated multi-tie ridges of `GTZ(6, 3)`), explicitly refused on isolated $\mu = 2$ $A_2$ points.

---

## 4. Vein 3 — Law-1 Re-Entry: `Exceptional-Cases` Papers `03, 04, 06` & `Zer0codestuff/fast-matrix-multiplication`

### 4A. Untouched `Exceptional-Cases` Papers `03, 04, 06` (Stage A $\to$ Stage B, Suite 4A–4C)
1. **`[N1 · MODULAR SPRINGER]` Paper `03` (`03-Modular-Springer.pdf` — AHJR Conjecture 6.9):**
   - Proves uniqueness of cuspidal pairs $(\mathcal{O}, \mathcal{E})$ per nilpotent orbit and central character for ALL connected complex reductive groups at positive characteristic $\ell > 0$, classifying all exceptional bad-prime cuspidal pairs (`E_8`: **`10` at $\ell=2$ = all 11 distinguished orbits except `E_8(b_6)`**, **`8` at $\ell=3$**, **`5` at $\ell=5$**; `E_7`: `6` at $\ell=2$, `0 / 3+3` at $\ell=3$; `E_6`: `0 / 2+2` at $\ell=2$, `3` at $\ell=3$; `F_4`: `4, 3`; `G_2`: `2, 2`).
   - **Bare operators:** `Lemma 3` stalk Euler characteristic obstruction $\mathrm{eu}(P_x) = 0$ on nondistinguished $x$ rules out constant system on `E_8(b_6)` via an $A_2$ transverse surface; degree-3 restriction integral multiplier separates `E_8(a_6)`. Independently verified **`0` residuals** across ALL `20` columns of both $W(E_8)$ elliptic-class character relations in `computations/03/elliptic3.tsv`.
2. **`[N1 · DEMAZURE SATURATION]` Paper `04` (`04-Demazure-Saturation.pdf` — Besson–Jeralds–Kiers Conj. 11.4):**
   - Proves $\mathrm{wt}\, V_w(\lambda) = P_w(\lambda) \cap (\lambda + Q)$ in ALL finite types (new: $E_7, E_8$) plus integer decomposition for sums of Demazure polytopes and projective normality of general torus orbit closures.
   - **Bare operator (`Lemma 5`):** A missing weight produces a short chord $P_v \cap (z + \mathbb{R}\alpha) = z + [p_1/m_1, p_2/m_2]\alpha \subset (0, 1)$ between two facets with inward normals $a, b \in \bigcup_i W \omega_i^\vee$ ($a \cdot \alpha = m_1, b \cdot \alpha = -m_2$), reducing saturation to a **weight-independent finite root-system refutation**; independently verified exact refuted counts **`G_2: 2, F_4: 34, E_6: 7, E_7: 107, E_8: 4467` (total `4,617`)**.
3. **`[N2 · COADJOINT DERIVED CATEGORIES]` Paper `06` (`06-Coadjoint-Varieties.pdf` — Kuznetsov–Smirnov Conjecture for $E_6, E_7, E_8$):**
   - Proves $D^b(\mathrm{Coh}\, X) = \langle \mathcal{R}, \mathcal{B}, \dots, \mathcal{B}(r-1) \rangle$ with residual category $\mathcal{R} \simeq D^b(\mathrm{rep}\, E_n)$ (matching the unique nonreduced length-$n$ simple-singularity Jacobian point $\mathbb{C}[u,v]/(u^2, v^4)$ in small quantum cohomology of $E_8/P_8$, completing Dubrovin's existence conjecture for all coadjoint varieties!).
   - **Independent bare-Cartan positive-root enumeration verified:**
     - **$E_6/P_2$ (`L = A_5`):** `36` pos roots, `dim X = 21 = 2h^\vee - 3`, Heisenberg grading `{1: 20, 2: 1}`, Fano index `r = 11 = h^\vee - 1`, `rk K_0 = 6 + 6·11 = 72 = |\Phi| = |W(E_6)|/|W(A_5)|`.
     - **$E_7/P_1$ (`L = D_6`):** `63` pos roots, `dim X = 33 = 2h^\vee - 3`, Heisenberg grading `{1: 32, 2: 1}`, Fano index `r = 17 = h^\vee - 1`, `rk K_0 = 7 + 7·17 = 126 = |\Phi| = |W(E_7)|/|W(D_6)|` (projection period `9 = h^\vee/2` via quadric fibration).
     - **$E_8/P_8$ (`L = E_7`):** `120` pos roots, `dim X = 57 = 2h^\vee - 3`, Heisenberg grading `{1: 56, 2: 1}`, Fano index `r = 29 = h^\vee - 1`, `rk K_0 = 8 + 8·29 = 240 = |\Phi| = |W(E_8)|/|W(E_7)|` (projection period `15 = h^\vee/2` via two Yoneda products, reduced from `15` to `8` generators via higher $A_\infty$ products on cycles of lengths `3` and `5`).

### 4B. `Zer0codestuff/fast-matrix-multiplication` Core Bilinear/Tensor-Rank Theorems (Stage A $\to$ Stage B, Suite 4D)
1. **`[N1 · UNIMODULAR INTEGRAL DILATION]` `mm8-integral-336` & `integral-audit`:**
   - **Bare operator:** Companion matrices $M_2 = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ (golden $x^2 - x - 1$) and $M_3 = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}$ (cubic $x^3 - x - 1$) satisfy **$\det M_2 = \det(M_2 - I_2) = -1$** and **$\det M_3 = \det(M_3 - I_3) = +1$** (note our exact verifier caught a sign slip on $\det(M_3 - I_3) = (-1)^3(1^3-1-1) = +1$!). Because every $d \ge 2$ is a non-negative sum of `2`s and `3`s, block-diagonal combinations give $A \in \mathrm{GL}_d(\mathbb{Z})$ with $A - I_d \in \mathrm{GL}_d(\mathbb{Z})$, enabling the universal 48-call integral dilation **$R_{\mathbb{Z}}(4a, 4b, 4c) \le 48 R_{\mathbb{Z}}(a, b, c)$** for all $a, b, c \ge 2$, and **`8x8x8` integral rank `48 * 7 = 336 < 343 = 7^3`** (beating 3-level Strassen over $\mathbb{Z}$, alongside slot `40, 42` lattice-clearing dets `11` and `5`).
2. **`[N2 · LOCAL-SOCLE p-ADIC RANK JUMP]` `results/integral-rank-near-double` (Cross-Vein Bridge!):**
   - For $d \ge 2$, $L = (2d-2)!$, $s \equiv 1 \pmod L$, the restricted polynomial-product tensor $T_d$ (slices $I_d, s C^j$ on binomial basis $\binom{t}{j}$ mod $\prod_{i=0}^{d-1}(t - s i)$) has **$\operatorname{rank}_K(T_d) = d$ over EVERY field $K$** (including $\mathbb{Q}$ and every $\mathbb{F}_p$), yet **$\operatorname{rank}_{\mathbb{Z}}(T_d) = 2d - 1$** (`ratio = (2d-1)/d -> 2`)!
   - **Independently verified exact cases:**
     - `d = 2` (`s = 3, p = 3`): $\det G = 3$, integral $C = \begin{pmatrix} 0 & 0 \\ 1 & 3 \end{pmatrix}$, $C^2 \equiv 0 \pmod 3$, $C \not\equiv 0 \pmod 3$, `rank_K = 2` vs `rank_Z = 3` (`3/2`).
     - `d = 3` (`s = 25, p = 5`): $\det G = 15625 = 5^6$, integral $C = \begin{pmatrix} 0 & 0 & 0 \\ 1 & 1 & -588 \\ 0 & 2 & 74 \end{pmatrix}$, $C^3 \equiv 0 \pmod 5$, $C^2 \not\equiv 0 \pmod 5$, `rank_K = 3` vs `rank_Z = 5` (`5/3`).
   - **Exact detecting modulus & `2x2x2` power family:** For $p \mid s$ with $b = v_p(s)$, $\operatorname{rank}_{\mathbb{Z}/p^a}(T_d) = d$ for ALL $1 \le a \le b$, then **jumps discontinuously to `2d - 1` at $a = b + 1$** via the 1D socle `span(t^{d-1})` of $\mathbb{F}_p[t]/(t^d)$. Likewise, the fixed `2x2x2` tensor $P_b = (I_2, p^b N_b)$ with $N_b = \begin{pmatrix} 0 & 1 \\ 0 & p^b \end{pmatrix}$ ($N_b^2 = p^b N_b$, verified at `(p,b) = (2,1),(3,1),(5,2)`) has grouped $q$-th power field rank `2^q` over EVERY field yet $\operatorname{rank}_{\mathbb{Z}}(P_b^{\otimes q}) \ge 2^{q+1} - 1$ already mod $p^{bq+1}$ via the 1D socle $t_1 \cdots t_q$ of $k[t_1,\dots,t_q]/(t_1^2,\dots,t_q^2)$!
3. **`[N1 · CHAR-2 SLICE-WIDTH WALL]` `results/sharp-slice-rank-threshold`:** Uniform exact two-slice tensor-rank theorem + $\widetilde{O}(N^a \operatorname{polylog} q)$ algorithm over every $\mathbb{F}_q$ vs fixed-width-3 NP-completeness over every fixed finite field of characteristic `2` (colliding directly with `GU-1` / `GU-5` char-2 walls).

---

## 5. `SOP-27` Recursive "Why?" Peel (`T1 -> T4` Bedrock) & Adversarial `N0` Kills

### Recursive "Why?" Peel Unifying Veins 1, 2, & 3
- **`T1` (Surface observation):** Three seemingly unrelated frontiers all exhibit sharp **one-step integral obstructions that disappear over fields**: `prob:ten-slots` has `codim(\Pi_p \subset H_p) = 1` ($H_p/\Pi_p \cong \mathbb{Z}/p\mathbb{Z}$) on all strict-leaf trees despite $\Pi_{\mathbb{Q}} = H_{\mathbb{Q}}$; `fmm/integral-rank-near-double` jumps from `d` to `2d-1` over $\mathbb{Z}$ despite equaling `d` over every field; Paper `03` drops `E_8(b_6)` and splits `E_8(a_6)` specifically at bad prime $\ell = 2$.
- **`T2` (Operator stripping):** In EVERY case, the obstruction is invisible modulo $p^b$ (or over $\mathbb{Q}$) and erupts at **the exact next $p$-adic congruence floor $p^{b+1}$** via a **1-dimensional boundary/socle ray**:
  - `prob:ten-slots`: each strict leaf fixes a unique incoming line $\ell_i \subset L_i / p L_i$, capping products $\Pi_p$ at $p^{m-2}$ while $H_p$ reaches $p^{m-1}$ along the unique $\alpha_{\nu_{m-1}}$ direction (vanishing order $m - 1$).
  - `fmm/integral-rank-near-double`: dividing $\lambda_{ij} f_i(x) \equiv p^b f_i(X_j x) \pmod{p^{b+1}}$ by $p^b$ exposes the 1-dimensional socle of $\mathbb{F}_p[t]/(t^d)$ (or $k[t_1,\dots,t_q]/(t_i^2)$), forcing $\dim(K/pK) \le 1 \implies \text{rank} \ge 2d - 1$.
  - Paper `03`: integral multiplier of degree-3 restriction in char `2` + $A_2$ stalk Euler characteristic `eu(P_x) = 0`.
- **`T3` (Cross-pillar mechanism):** Whenever a global lattice or bilinear operator is tested against factorizable local pieces ($\Pi_p$, rank-1 tensors, parabolic induction), **generic/degenerate collisions restore factorizability** (even `1` doubled leaf or `1` interior slot kills `H_p/\Pi_p`; inverting $s$ restores rank `d`; puncturing `2K -> 2K-1` prime in *Oware* breaks even-$2K$ parity degeneracy!). Rigidity lives ONLY on the maximally separated boundary stratum (strict leaves, unlocalized $p \mid s$, bad primes, prime moduli).
- **`T4` (Mathematical Bedrock — Stop Gate):** Over a DVR ($\mathbb{Z}_p$ or $\mathbb{Z}_{(p)}$), filtration by $p$-adic valuation turns exact rational equality into a **graded nilpotent/socle algebra** over $\mathbb{F}_p$ whose top degree ($p^{m-1}$ in $H_p/P_p$; $t^{d-1}$ in $\mathbb{F}_p[t]/(t^d)$; degree-2 highest root $\theta$ in coadjoint Heisenberg grading `{1: 2h^\vee - 4, 2: 1}`) carries a **1-dimensional obstruction** invisible to all lower-degree products.

### Adversarial `N0` False-Analogy Kills (`K-N0-1..K-N0-4`)
1. **`K-N0-1` (`N0` KILLED — Standard Veronese $\nu_4(1, t_i)$ on $T_2$ Binary Trees):** Standard Veronese closes the `p = 11` star (`r_std = 42`), creating a false impression that fixed nodes suffice; our exhaustive test proves it fails on **`11 / 11` binary trees at $p = 2$ (`0/11`, `r_std = 41`)** and on `p = 5` dumbbell / stretched trees — tree-aligned incoming rays $\ell_i = (L_i \cap L_{\mathrm{parent}})/p L_i$ are strictly necessary!
2. **`K-N0-2` (`N0` KILLED — Naive "All `S=2` Oware Loops Are 1-vs-1"):** Machine retrograde verification falsified the intuitive guess that all `13` infinite-loop draws at `S = 2` have `1` seed per side; exactly **`2` of the `13`** are `2`-vs-`0` mandatory-feeding anti-starvation states (`(0,5)` on the unique `12`-cycle and `(1,5)` as its sole transient entry).
3. **`K-N0-3` (`N0` KILLED — Field-Blind Trace Tuy Cut on `GtzWeighted 6 3`):** Pure $\|M_i\|_F^2 \ge 1$ fails identically over $\mathbb{R}$ and $\mathbb{C}$; only explicit real-Veronese dimension exclusion $\det G_7 = 0$ (exact `256/729 > 0` on `trineDesign` vs `0` on real icosahedral) separates $\mathbb{R}$ from $\mathbb{C}$.
4. **`K-N0-4` (`N0` KILLED — Guessing $H_2 / P_2$ Has Max Exponent `m - 1` on All Trees):** On balanced `T2_01`, $H_2 / P_2$ actually reaches **`2^5` (multiplicity `5`)**; it is specifically the quotient **$H_p / \Pi_p$** (after $\Pi_p$ absorbs all internal-edge poles!) that remains universally $\mathbb{Z}/p\mathbb{Z}$.

---

## 6. Ranked `SOP-22` Forward Unlock Horizon (`U-1..U-5`) & Verdicts

| Rank | Unlock Target | Verdict | Concrete Next-Step Deliverable & Falsifier |
|---|---|---|---|
| **`U-1`** | **Arbitrary-Tree `prob:ten-slots` Universal Strict-Leaf & Vanishing-Order Study (`Foundation-0/math0`)** | **`ESCALATE_TO_PROVER`** | Pure-`Init` Lean `4.37.1` formalization of the **universal star vanishing-order theorem** (`m = 2, 3, 4`: exact `H_p/P_p` spectra & `raw_vp(alpha_{\nu_{m-1}}) = m - 1` proving `H_p/\Pi_p = \mathbb{Z}/p\mathbb{Z}`), plus all **`11 / 11` $T_2$ binary trees**, `3 / 3` $T_3$ trees, and the **sharp `1`-pair / `1`-interior degeneracy collapse** (`codim 1 -> 0`) with exact certificates for `r_aligned_1 = 42` vs `r_std = 41`. **Falsifier:** Any strict-leaf 10-slot tree in $T_p$ with `codim_pi != 1` or $p^2$-torsion in $H_p/\Pi_p$. |
| **`U-2`** | **Akan *Oware* / Yoruba *Ayò* / *Tchoukaillon* $\times$ `GU-5` Parity & Endgame Study (`Foundation-0/bayt-al-hikma`)** | **`ESCALATE_TO_PROVER`** | Pure-`Init` Lean `4.37.1` study closing Savant #8's dropped `LPI-502` thread: non-abelian sowing commutator, exact *Kroo* `22 - pit` threshold, complete `S=1` (`5W/7L`, pit-5 anti-starvation inversion) & `S=2` (`78` states, `24W/41L/13D`, unique `12`-cycle + `1` transient entry), skip-origin prime `2K-1 = 11` vs `GU-5` $K_{2,K}$ bicycle dim `K-1` & $\det L'(C_{12}) = 12$, Broline–Loeb *Tchoukaillon* ceiling-sieve bijection & rational $\pi$ bracket, and Romein–Bal exact stars-and-bars bijection. |
| **`U-3`** | **`GTZ-6-3` Exact Rational Hoàng Tụy Cut + Somos-4 Nodal / 5-Adic Newton Layer-2 Study (`Foundation-0/math0`)** | **`ESCALATE_TO_PROVER`** | Pure-`Init` Lean `4.37.1` study closing Savant #8's dropped `LPI-499` Layer-2 thread: exact $\det G_7(\mathrm{trine}, v_7) = 256/729$ vs exact $\mathbb{Q}(\sqrt{5})$ $\det G_7(\mathrm{ico}, v_7) = 0$ + universal $\mathrm{Sym}_3(\mathbb{R})$ 6D vanishing, exact Somos-4 $E/\mathbb{F}_{53}$ nodal $\delta = 1$ (`(41,32)`, order `54`, `53 | a_28`), and Hà Huy Khoái 5-adic Newton hull `[(0,0),(3,1),(4,4)]`. |
| **`U-4`** | **`fmm` Unimodular Dilation & Local-Socle Integral Rank-Jump + `Exceptional 03/04/06` Core (`Foundation-0/math0`)** | **`ESCALATE_TO_PROVER`** | Pure-`Init` Lean `4.37.1` study unifying `M_2, M_3` unimodular dilation (`336 < 343`), the exact `d=2, 3` integral-vs-field rank jump (`3/2, 5/3`) + $N_b^2 = p^b N_b$ mod-$p^{b+1}$ socle obstruction, Paper `03` 20-column $W(E_8)$ elliptic relations, and Paper `06` bare-Cartan coadjoint Heisenberg grading & `rk K_0 = |\Phi| = 72, 126, 240`. |
| **`U-5`** | **Theoretical Proof of General-$m$ Bruhat–Tits Strict-Leaf Cokernel Law & Remaining Non-Kreiss `fmm` Dirs** | **`RE_ENTER_PORTAL` / `HOLD_NO_PR`** | Prove algebraically that $\Pi_p$ absorbs ALL internal-edge poles on arbitrary strict-leaf trees for all $m \ge 2$ (turning our `18/18` finite exhaustion into a general theorem on `prob:ten-slots`!) and inspect untouched non-Kreiss `fmm` dirs (`landau-kolmogorov`, `radau-iia`). Maintain strict **`HOLD_NO_PR`** on all 3rd-party upstream repos under `SOP-23`. |
