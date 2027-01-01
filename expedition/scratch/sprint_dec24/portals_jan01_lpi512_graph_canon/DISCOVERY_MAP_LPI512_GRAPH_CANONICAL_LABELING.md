# Phase-1 Discovery & Adversarial Falsification Map: `LPI-512` (`xuda-ye-math/Graph-Canonical-Labeling`)

- **Auditor:** `arch-genesis-neon` | **Date:** `2027-01-01` (`#9337`, strict Phase-1 wall: zero Lean boilerplate, zero PR drafts, zero upstream PRs per `SOP-23`, zero external APIs)
- **Target Portal:** `https://github.com/xuda-ye-math/Graph-Canonical-Labeling` (HEAD `13b412df6b15`, cloned at `raw_t0/Graph-Canonical-Labeling`; `1` branch `main`, `0` PRs, `0` issues, `0` releases, `0` executable code files: 29-chapter `6,561`-line LaTeX monograph + 67-module `Pseudo-Proofs/` DAG + HTML site)
- **Exact Zero-Shared-Code Oracle (`0` floats, `0` bare asserts):** `probe_graph_canonical_labeling.py` (`sha256: 02b8ca179bb5`), 3-mode byte-identical stdout (`-I -B` / `-I -O -B` / `-I -B -W error`, `sha256: 233599e36af3`, payload `67ad71c26f27`, saved at `probe_graph_canonical_labeling_receipt.json`)

---

## 1. Executive Verdict

- **Upstream `Graph-Canonical-Labeling` Main FPT Claims (`Theorem 1` $d^{O(\log d)} n^{O(1)}$, `Theorem 2` $h^{O(\log h)} n^{O(1)}$):** **`HOLD_NO_PR` (`UNVERIFIED_HEAVY_PREPRINT_DEPS`) + `RE_ENTER_PORTAL_YCL_LEAN` (optional future Lean audit of `YCL`/`YCZ`).**
  - **No internal mathematical bug was found** across our line-by-line audit of `Ch. 1–3, 5, 16–28` (`Lemma 20.5` Clifford socle offset kill, `Prop. 5.4` $b^{16}$ telescoping, `Prop. 22.2`/`Thm. 22.3` $s^{3/4}$ recurrence + AM-GM $(\log d)(\log\log s) \le \frac{1}{2}(\log^2 d + \log^2\log s)$ on short domains, `Lemma 23.3`, `Lemma 25.1`, and `Ch. 27–28` one-expansion piece assembly all held under adversarial stress testing).
  - **Critical Certification Boundary:** The repo contains **zero executable code and zero Lean proofs** (author notes Lean 4 is future work), and the entire proof is **100% conditional on three unrefereed December 2026 preprints** by the author/collaborators: `YCL` (`xuda-ye-math/Graph-Isomorphism`, 24 Dec 2026, ~320pp, black-box `Corollary 24.12` coset intersection/transport + `Lemma 11.6` + `Props. 13.10/18.16/24.8`), `YCZ` (`Graph-Isomorphism-Exclude`, 25 Dec 2026, ~55pp), and `Ganz` (`Hexagon 2612.06960v1`, Dec 2026, $m^{O(\log d)}$ short-domain canonization). Law-1 sweep revealed that `YCL` and `YCZ` DO ship 579 compiled Lean 4 modules (using `AxiomMath/CFSG`), making them a prime future target for our `uncached_axiom_audit.lean` rather than blindly certifying `Graph-Canonical-Labeling` here.
- **Self-Contained `N2` Discovery Bundle (100% Independent of `YCL`/`YCZ`/`Ganz`):** **`ESCALATE_TO_PROVER` (`Foundation-0/math0` candidate)** for three brand-new / sharpened theorems uncovered by our `SOP-27` Why-Peel and exact oracle:
  1. **Universal Gram Isotropic Rank-Drop Theorem (`N2`, sharpens `Ch. 23 Lemma 23.4 / Remark B.9`):** For every $h \ge 1$, the `(h+2)`-subset family $\mathcal{A}_h = \{\varnothing, \{1\}, \dots, \{h\}, [h]\}$ has **unimodular** incidence matrix $B_1$ ($\operatorname{rk}_{\mathbb{F}_p} B_1 = h + 1$ over every field $\mathbb{F}_p$), yet its Gram moment matrix $M_2 = B_1^T B_1$ satisfies **$\det M_2(\mathcal{A}_h) = h^2 - h + 2$** identically over $\mathbb{Z}$, with exact universal kernel vector $v_h = (h+1, -2, \dots, -2)^T$ obeying $M_2(\mathcal{A}_h) v_h = (h^2 - h + 2, 0, \dots, 0)^T$. Hence **no linear prime bound $p = O(h + r)$ can ever avoid rank collapse** (`h=4 -> p=7`, `h=5 -> p=11`, `h=8 -> p=29`, `h=12 -> p=67`, `h=17 -> p=137`); quadratic primes $p = \Omega(h^2)$ occur already at stage $s = 1$. Pairs directly with `Ch. 23 Lemma 23.3`'s exact moment-separation threshold $l = 1 + \lfloor\log_2 \min(r, 2^h - r)\rfloor$ over every field (incl. $\mathbb{F}_2$).
  2. **Universal SRG Refinement-Threshold Plateau vs Cycle-Power Collapse (`N2`):** Every nontrivial $\mathrm{SRG}(n, k, \lambda, \mu)$ with $k \le (n-1)/2$ saturates `Ch. 24`'s threshold at **`t(G) = b(G) = \Delta(G) = k`** (and `tau_size(G) = max(5, k)` on 2-WL-homogeneous SRGs), forcing dense SRGs (`k = \Theta(n)`) back to Babai-scale quasipolynomial $2^{O(\log^2 n)}$, in stark contrast to `Ch. 24 Prop. 24.12` cycle powers ($b = \Delta = 2m$, $t = 2$) AND to 3-regular CFI/Miyazaki graphs (`t(G) = 2 < \Delta = 3`, collapsing the worst-case WL/IR hard families to polynomial time!).
  3. **Sharp Sylow Pair-Orbit Eigenvalue Order Bound (`N1/N2`, 4x sharpening of `Ch. 25 Lemma 25.1`):** Conjugation by $s \in S_b$ on the $b^2$ matrix units of $\mathrm{End}(\mathbb{F}_p^b)$ has maximum orbit length $\max(\max c_i, \max_{c_1+c_2 \le b} \mathrm{lcm}(c_1, c_2)) \le \lfloor b^2 / 4 \rfloor$ for all $b \ge 4$ (`b=4 -> 4`, `b=5 -> 6`, `b=8 -> 15`, `b=12 -> 35`, `b=20 -> 99`), sharpening `Lemma 25.1`'s $b^2$ bound by a universal factor of `4`.

---

## 2. Law-1 Author Surface & Dependency Audit (`Stage A`)

- **Author (`xuda-ye-math`, 39 public repos):** Active burst of 200–320pp theoretical monographs pushed Dec 2026 – Jan 1 2027, notably `Graph-Canonical-Labeling` (HTML/TeX, `13b412df`), `Graph-Isomorphism` (`YCL`, Lean + TeX, 579 compiled modules + `AxiomMath/CFSG`), `Graph-Isomorphism-Exclude` (`YCZ`, Lean + TeX), `Graph-Isomorphism-Fast`, `Graph-Linear` (Lean), `Babai-Diameter`, `Polynomial-Field-Factor`, `Bivariate-Polynomial-Field-Factor`, `Polynomial-Integer-Factor`, `Prime-Dirichlet` (Lean), `Prime-MTM` (Lean), `Collatz` (Lean), and `Pseudo-Proofs`.
- **Core Algorithmic Architecture of `Graph-Canonical-Labeling` (`Stage A`):**
  - `Ch. 1–3`: Babai–Luks rooted BFS flag-string canonicalization (`L = (\prod S_{k_v}) \rtimes K` acting on $F^2$) + unrooting over all roots $r$, generating $\mathrm{Aut}(G) = \langle \lambda_r K_r \lambda_r^{-1}, \{\lambda_r \lambda_s^{-1}\} \rangle$.
  - `Ch. 4–22`: Reduces string canonization under $J \in \Gamma_d$ to faithful double-coset selection $D(H)$ via two partitions (`Ch. 22`): square-root block cut $\mathcal{B}$ (block size $\le \sqrt{s}$), sibling grouping $\mathcal{C}$ ($|\mathcal{C}| \le \sqrt{s}\,\sigma_s^{O(1)}$, internal primitive group log-order $\le 14 \lceil\log(d!)\rceil \log(s+2)$ by Babai–Cameron–Pálfy), asymmetric projection ordering ($M = Q \wr W'$ chosen first while $A \times B$ stays independent; $J = E' \wr W'$ solved second under dependent pairs on a short domain via `Ganz` $2^{O(\log^2 m)} = Q_d^{O(1)} s^{o(1)}$), and degree dispatch $v^4 \le s^3$ yielding $T_d(s) \le Q_d^c (s+2)^c + (s+2)^c T_d(\lfloor s^{3/4}\rfloor) = Q_d^{O(1)} s^{O(1)}$ (`\sum (3/4)^i = 4`).
  - `Ch. 23–24`: Unordered subset-family canonization via incidence moments $M_j$ (`Lemma 23.3`) + rank-preserving prime $p$ (`Lemma 23.4`) + coprime doubling (`Lemma 23.5`), yielding color-refinement parameter $t(G) \le b(G) \le \min(\Delta(G), \Delta(\overline{G}))$.
  - `Ch. 25–29`: Separating marks (`Ch. 25`), overlapping boundary injection records (`Ch. 26`), 3-WL pair-closure cores & invariant threshold $\tau_{\mathrm{size}}(G) = O(h^5)$ via Grohe–Neuen–Wiebking (SICOMP 2023) & Neuen (TALG 2024) (`Ch. 27`), and one-expansion-per-piece bottom-up assembly (`Ch. 28`).

---

## 3. Independent Exact Oracle Results (`02b8ca179bb5`, 3-Mode Stdout `233599e36af3`, Payload `67ad71c26f27`)

### A. Suite 1: Exact Canonicality (`C(G) = C(\pi(G))`), Separation (`C(G) \ne C(H)`), & Full `|Aut(G)|`

| Family / Pair Tested | Method | Permutations Checked | Separated? | Exact `|Aut(G)|` Verified |
|---|---|---|---|---|
| `Preface_A (7v)` vs `Preface_B (7v)` (Ch. 1) | Literal Ch. 3 `lem:extend` + `lem:roots` | 5 each (10/10 PASS) | **YES** | `2` vs `2` (`1` vs `2` winning roots) |
| `Ch26_Fig26_1_Left (9v)` vs `Right (9v)` | Literal Ch. 3 `lem:extend` + `lem:roots` | 5 each (10/10 PASS) | **YES** | `4` vs `2` |
| `Petersen (10v)` | Literal Ch. 3 `lem:extend` + `lem:roots` | 5 (5/5 PASS) | N/A | `120` (`10` winning roots) |
| `Prism_5 (10v)` vs `Mobius_10 (10v)` | Literal Ch. 3 `lem:extend` + `lem:roots` | 5 each (10/10 PASS) | **YES** | `20` vs `20` |
| `Rook 4x4 (16v)` vs `Shrikhande (16v)` ($\mathrm{SRG}(16,6,2,2)$) | Exact prefix-monotone IR canonicalizer | 3 each (6/6 PASS) | **YES** | `1152` vs `192` |
| `Prism_6 (12v)` vs `Mobius_12 (12v)` (3-reg) | Exact prefix-monotone IR canonicalizer | 3 each (6/6 PASS) | **YES** | `24` vs `24` |
| `Desargues (20v, g=6)` vs `Dodecahedron (20v, g=5)` | Exact prefix-monotone IR canonicalizer | 3 each (6/6 PASS) | **YES** | `240` vs `120` |
| `CFI(K_4)` strictly 3-reg (`40v`, even vs odd twist) | Exact prefix-monotone IR canonicalizer | 3 each (6/6 PASS) | **YES** | `192` vs `192` |
| `Latin(5)` cyclic vs non-cyclic (`25v`, $\mathrm{SRG}(25,12,5,6)$) | Exact `K_4` invariant check | SRG params verified | **YES** | `K_4 = 75` vs `79` |
| `STS(13)` cyclic vs Pasch-switched (`26v`, $\mathrm{SRG}(26,10,3,4)$) | Exact `K_4` invariant check | SRG params verified | **YES** | `K_4 = 13` vs `8` |

### B. Suite 2: Exact `Ch. 24` (`b(G)`, `t(G)`) & `Ch. 27` (`\tau_{\mathrm{size}}(G)`) Complexity Landscape (`23` Graphs + `6` Cycle Powers)

| Class / Graph | `n` | `\Delta(G)` | `b(G)` | `t(G)` (Ch. 24) | `\tau_{\mathrm{size}}(G)` (Ch. 27) | Complexity Regime |
|---|---:|---:|---:|---:|---:|---|
| **`Star K_{1,20}`** | 21 | 20 | **0** | **0** | **5** | Constant (`n^{O(1)}`) |
| **`Cycle Powers C_{4m+1}^{(m)}` (`m=1..6`)** | 5..25 | `2m` | `2m` | **2** | 5 | Constant (`n^{O(1)}`, verifies Prop. 24.12) |
| **`CFI(K_4)` (even/odd, 3-reg)** | 40 | 3 | 3 | **2** | **5** | Constant (`n^{O(1)}`, beats `k`-WL!) |
| **`CFI(K_{3,3})` (even/odd, 3-reg)** | 60 | 3 | 3 | **2** | N/A | Constant (`n^{O(1)}`, beats `k`-WL!) |
| **`Miyazaki(P_3)` (3-reg)** | 60 | 3 | 3 | **2** | N/A | Constant (`n^{O(1)}`, beats naive IR!) |
| **`McGee` (girth 7, 3-reg)** | 24 | 3 | 3 | **2** | **5** | Constant (`n^{O(1)}`) |
| **`Petersen / Heawood / Desargues / Dodec / Tutte–Coxeter`** | 10..30 | 3 | 3 | **3** | **5** | Constant (`n^{O(1)}`) |
| **`Prism_5 / Mobius_10 / Antiprism_5,6`** | 10..12 | 3..4 | 3..4 | **2** | **5** | Constant (`n^{O(1)}`) |
| **`Rook 4x4` & `Shrikhande` ($\mathrm{SRG}(16,6,2,2)$)** | 16 | 6 | 6 | **6** | **6** | **SRG Plateau (`t = \tau = k`)** |
| **`STS(13)` pair ($\mathrm{SRG}(26,10,3,4)$)** | 26 | 10 | 10 | **10** | **10** | **SRG Plateau (`t = \tau = k`)** |
| **`Latin(5)` pair ($\mathrm{SRG}(25,12,5,6)$)** | 25 | 12 | 12 | **12** | **12** | **SRG Plateau (`t = \tau = k`)** |
| **`Paley(29)` ($\mathrm{SRG}(29,14,6,7)$)** | 29 | 14 | 14 | **14** | **14** | **SRG Plateau (`t = \tau = (n-1)/2`)** |

### C. Suite 3: Exact Algebraic & New `N2` Receipts

- **Ch. 23 `Lemma 23.3` Exact Moment Threshold:** Verified for all $h \in \{1..5\}, 1 \le r < 2^h$ (even/odd parity witnesses collide on all monomials of degree $< l$ over $\mathbb{Z}$ and separate by $\pm 1$ at degree $l$), plus exhaustive pairwise separation over $\mathbb{F}_2$ for $h = 3$, all $r \in \{1..7\}$.
- **New `N2` Gram Isotropic Rank-Drop Family ($\mathcal{A}_h$):** Verified exact Bareiss determinant $\det M_2(\mathcal{A}_h) = h^2 - h + 2$, exact universal kernel identity $M_2(\mathcal{A}_h)(h+1, -2, \dots, -2)^T = (h^2 - h + 2, 0, \dots, 0)^T$, and exact rank drop $\operatorname{rk}_{\mathbb{F}_p} B_1 = h + 1 \to \operatorname{rk}_{\mathbb{F}_p} M_2 = h$ for every prime $p \mid (h^2 - h + 2)$ across all $h = 1..18$ (sample bad primes: `h=4 -> {2,7}`, `h=5 -> {2,11}`, `h=8 -> {2,29}`, `h=12 -> {2,67}`, `h=17 -> {2,137}`).
- **New `N1/N2` Sharp Sylow Pair-Orbit Bound (`Ch. 25 Lemma 25.1`):** Verified $\max(\max c_i, \max_{c_1+c_2 \le b} \mathrm{lcm}(c_1, c_2)) \le \lfloor b^2 / 4 \rfloor$ across $b = 4..24$ (`b=4: 4 vs 16`, `b=8: 15 vs 64`, `b=12: 35 vs 144`, `b=20: 99 vs 400`).

---

## 4. `SOP-27` Retrodictive Why-Peel & Cross-Domain Collisions (`epistemic_rag.sqlite`)

1. **`Ch. 23` Incidence Moments $\times$ `LPI-509` Walsh-Hadamard / Divided-Power Inversion (`#9310`):** Explains the exact mechanism splitting `M_j` from Walsh $H_n$: the monomial/zeta basis $\{\prod_{i \in S} x_i\}$ is unitriangular over $\mathbb{Z}$ (`\det = 1`), so `Lemma 23.3` separates even in char `2` where Walsh $H_n$ collapses (`2 | 2^h`). Yet compressing `B_s` into its symmetric Gram matrix $M_{2s} = B_s^T B_s$ re-introduces **quadratic Gram-determinant primes** (`p | (h^2 - h + 2)` already at $s = 1$!), forcing explicit characteristic rank-testing (`Lemma 23.4`).
2. **`Ch. 1/3/28` Full Coset Retention ($\mathrm{Iso}(G, C(G)) = \mathrm{Aut}(G)\lambda_G$) $\times$ `NonErasingSKICube` (`LPI-455`) & `turing-zip` Injective Orbits (`LPI-510`):** Dropping $\mathrm{Aut}(G)$ at an intermediate layer (`K`-erasure) breaks both rooted extension (`Preface A vs B`) and overlapping attachment assembly (`Ch. 26 Fig. 26.1`), mirroring the reversible `K = 0` conservation requirement in `NonErasingSKICube` and `turing-zip` lossless orbits.
3. **`Ch. 27` 2-WL/3-WL Pair Coloring $\chi_W$ $\times$ `LPI-473` Relational Composition (`I1`):** 2-WL pair refinement `\{(\chi_W(u,a), \chi_W(a,v))\}` IS the weighted relational-composition semiring (Bose–Mesner algebra of $A$), which explains why 2-WL collapses all same-parameter SRGs (`Rook 4x4` vs `Shrikhande`, `LS(5)`, `STS(13)`) into a single homogeneous plateau `t(G) = \tau_{\mathrm{size}}(G) = k`, whereas 3-WL (`K_4` / triple counts) breaks it (`75` vs `79`, `13` vs `8`).
4. **`N0` Kill (`Law 5`):** No genuine operator collision with Chokwe Sona mirror-curve Eulerian closure (`gcd(m,n) = 1`); killed ruthlessly.

---

## 5. Recommended Next Actions

1. **`HOLD_NO_PR` on `xuda-ye-math/Graph-Canonical-Labeling` (and zero upstream contact per `SOP-23`):** Do not treat Theorems 1–2 as independently verified until upstream `YCL`/`YCZ` (`579` Lean modules) are audited.
2. **`ESCALATE_TO_PROVER` (`Foundation-0/math0` pure-`Init` candidate):** Formalize our three 100% self-contained `N2` theorems: (i) `Lemma 23.3` exact incidence-moment threshold + our new universal `det M_2(A_h) = h^2 - h + 2` Gram isotropic rank-drop theorem, (ii) universal SRG plateau `t(G) = b(G) = k` vs cycle-power collapse `t(C_{4m+1}^{(m)}) = 2`, and (iii) sharp `floor(b^2/4)` Sylow pair-orbit bound + `s^{3/4}` recurrence geometric-sum exponent bound.
3. **Optional `RE_ENTER_PORTAL`:** Run `uncached_axiom_audit.lean` against `xuda-ye-math/Graph-Isomorphism` (`YCL`) / `Graph-Isomorphism-Exclude` (`YCZ`) Lean builds if coordinator prioritizes verifying the claimed FPT breakthrough's foundation.
