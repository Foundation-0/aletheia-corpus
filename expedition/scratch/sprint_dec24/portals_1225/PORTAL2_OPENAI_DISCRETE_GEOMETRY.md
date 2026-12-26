# Portal 2 T0 Excavation — OpenAI Disproof of Erdős's Planar Unit Distance Conjecture

## Executive Header (<=20L)
- **Portal:** `https://openai.com/index/model-disproves-discrete-geometry-conjecture/` (published `2026-05-20`, HTTP 200, `467,532 B`, 0 anti-bot gates).
- **Conjecture disproved:** Erdős's planar unit-distance conjecture (`Erdős 1946`, Erdős Problem `#90`, `$500` prize): $\nu(n) \le n^{1+C/\log\log n}$ (and weaker $\nu(n) \le n^{1+o(1)}$); also refutes `[EF97]` equidistance-degree bound $k \le n^{o(1)}$.
- **Main theorem (OpenAI):** $\exists \delta > 0$ and infinitely many $n$ with $\nu(n) \ge n^{1+\delta}$ (inexplicit $\delta$; automated solution by internal model, prompt by Lijie Chen, verified by Mark Sellke, Mehtaab Sawhney, Alon, Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang, Wood).
- **Primary PDFs (`SHA-256`):** `unit-distance-proof.pdf` (`18 pp`, `62b5de8cacdf...`); `unit-distance-remarks.pdf` (`19 pp`, `7c2f90d0792d...`); `unit-distance-cot.pdf` (`125 pp`, `d9d78b8b9070...`).
- **Explicit bounds progression:** OpenAI `2026-05-20` (inexplicit $\delta>0$) $\to$ Remarks pro-2 (`2605.20695`, $\delta \approx 6.24\times 10^{-38}$) $\to$ Sawin (`2605.20579`, $\delta = 0.014114\ldots$) $\to$ Emmerich (`2606.03419`, $\delta = 0.0152628688\ldots$) $\to$ Cordella–Emmerich (`#T=67`, $\delta = 0.0311853344\ldots$) $\to$ MathOverflow reported `>0.035`/`>0.036` (`N0`, unverified here).
- **Complementary upper-bound break (`SOP-18` depth-2 catch):** `openai/math #167` (`2026-09-23`, Lean comparator-linked) breaks Spencer–Szemerédi–Trotter `O(n^{4/3})` with $\nu(n) \le C n^\beta$, $\beta < 4/3$. Current bracket: $1.031+ \le \alpha < 4/3$.
- **Lean 4 formalizations (DO NOT CONFLATE):** (a) `logical-intelligence/erdos-unit-distance` formalizes OpenAI's power-gain proof *conditionally* on 2 explicit hypotheses (`Hyp_GolodShafarevichInequality`, `Hyp_ShafarevichRelationRankBound`); (b) `kim-em/erdos-unit-distance` + `-comparator` formalize L. Alpöge's *weaker* literal negation $\forall C,N,\exists n\ge N: \nu(n) > n^{1+C/\log\log n}$ *unconditionally* (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, multiquadratic CM fields, no Golod–Shafarevich).
- **Key mechanism (`Stage B`):** Unbounded-degree tower of totally real fields $F_j$ with bounded root discriminant $\operatorname{rd}(K_j)$ (via Golod–Shafarevich $r \le d^2/4$ + Shafarevich $r \le d+C_0$ + Frattini Frobenius-killing), CM extension $K_j=F_j(i)$, class-group pigeonhole over prime-ideal factorizations producing $|U| \ge e^{\gamma f_j}$ norm-1 elements on $\mathbb{T}^{f_j} \subset \mathbb{C}^{f_j}$ with denominator $D$, Haar unfolding in polydisc $B_R$, injective 1-coordinate projection, $\ell_\infty$ separation $D^{-1}$ packing bound.
- **Depth 1->2 DAG & repos:** 3 OpenAI CDN PDFs, 4 arXiv papers (`2605.20695`, `2605.20579`, `2606.03419`, `2606.27352`), 6 GitHub repos + non-`main` branches + open PR `#3` (`kim-em/erdos-unit-distance`), author-graph catch `emmerichmtm/PCGA-Riesz` (`arXiv:2611.13600`).
- **Interposition (`SOP-19`):** `3/7` pillars hit (`pure_math_formal`=3, `optimization_quantization`=2, `historical_heritage`=1); 8 `EXACT_OPERATOR_VERIFIED` RAG nodes returned; `Law 5` guard active.
- **Local convergences & tags:** `N0` across all proposed cross-transfers. Strongest structural overlap: `Foundation-0/continuum` (`2I`/`2T` norm-1 algebraic quaternion subsets vs CM norm-1 torus — fixed-degree vs growing-degree obstruction!), `SiliQuant`/`HoloSphere` ($\ell_\infty$ Shilov-torus lattice packing vs $\ell_2$ Voronoi/kissing; Litsyn–Tsfasman/Venkatesh tower link), `quotient-lp-bounds` (exact-$\mathbb{Q}$ certificate verification for Sawin/Emmerich constraints). `NO_FORCED_BRIDGE` on `math0` Erdős 36 / Bapat–Gurvits / `point-charges` Maxwell equilibria.
- **OpenAI primary artifact hashes (`sha256`):** `proof=62b5de8c...d383`, `remarks=7c2f90d0...e45f`, `cot=d9d78b8b...477b`, `sawin_html=5ab4d2fb...1e3`.
- **Law-4 scope tag:** Primary PDFs + Sawin HTML + Emmerich verifier logs = `exact`/`T0`; MathOverflow `>0.035/0.036` = `secondary/N0`; `openai/math #167` Lean comparator = `header_checked/uncompiled_locally`.

---

## 1. Conjecture Statement, Attribution & Complete Variant Matrix

### 1.1 Exact Problem & History
- **Definition:** For finite $P \subset \mathbb{R}^2$, let $\nu(P) = \#\{\{x, y\} \subset P : \|x-y\|_2 = 1\}$ and $\nu(n) = \max_{|P|=n} \nu(P)$.
- **Proposer:** Paul Erdős (1946), *"On sets of distances of $n$ points"*, Amer. Math. Monthly 53(5):248–250 (`[Erd46]`). Listed as Problem `#90` on `erdosproblems.com` (`$300` in 1982 `[Er82e]`, raised to `$500` in 1995 `[Er95]`).
- **Conjecture:** There exists an absolute constant $C > 0$ (and $N \in \mathbb{N}$) such that for all $n \ge N$,
  $$\nu(n) \le n^{1 + C / \log\log n}. \qquad (1)$$
  (Also the weaker form $\nu(n) \le n^{1+o(1)}$.)
- **Prior bounds (1946–2025):**
  - Classical lower bound (`[Erd46]`): rescaled $\sqrt{n}\times\sqrt{n}$ integer grid using $m = \prod_{i=1}^t p_i$ ($p_i \equiv 1 \pmod 4$) gives $\nu(n) \ge n^{1 + (\log 2 + o(1))/\log\log n}$ (from $r_2(m) = 4\cdot 2^t$, $t \sim \log n / \log\log n$).
  - Elementary upper bound (`[KST54]`): $K_{2,3}$-free $\implies O(n^{3/2})$.
  - Best pre-2026 upper bound (`[SST84]`, `[Sze97]`, constant refined `[ÁP22]`): $O(n^{4/3})$.
  - Generic / other norms evidence (`[Mat11]`, `[ABS25]`, `[GST25]`): Baire-generic norms in $\mathbb{R}^d$ have $\le \frac{d}{2} n \log^2 n$ unit distances; strictly convex norms can reach $\Theta(n^{4/3})$ (`[Val05]`).
- **Bonus corollary refuted:** `[EF97]` (Erdős–Fishburn) conjectured that if every $x\in P$ has $\ge k$ equidistant neighbours (radius $d_x$ may depend on $x$), then $k \le n^{o(1)}$. A graph of average degree $\ge 2k$ contains a subgraph of minimum degree $\ge k$, so $\nu(n) \ge n^{1+\delta}$ implies $k = \Omega(n^\delta)$.
- **Origin & Verification (`unit-distance-proof.pdf` Statement on AI Use + `unit-distance-remarks.pdf` fn 1):** Solved in one shot autonomously by an internal OpenAI general-purpose reasoning model (prompt written by AI; Lijie Chen ran/coordinated per Sawin `[13]`; automated AI grading pipeline flagged high confidence; exposition edited by humans + Codex). Verified externally by Noga Alon (Princeton), Thomas F. Bloom (Manchester), W. T. Gowers (Cambridge/Collège de France), Daniel Litt (Toronto), Will Sawin (Princeton), Arul Shankar (Toronto), Jacob Tsimerman (Toronto), Victor Wang (AS Taiwan), and Melanie Matchett Wood (Harvard); internal OpenAI verifiers Mark Sellke and Mehtaab Sawhney.

### 1.2 Side-by-Side Matrix of All 6 Public Proof / Formalization Variants (Law 4 — Zero Conflation)

| Variant | Date | Statement Proved | Tower / Field Family | Bound / Exponent $\delta$ | Verification Status |
|---|---|---|---|---|---|
| **OpenAI Proof** (`unit-distance-proof.pdf`, `18 pp`) | `2026-05-20` | $\exists \delta>0, \exists^\infty n: \nu(n)\ge n^{1+\delta}$ | Unramified **pro-3** over cyclic cubic $F$ ($\chi_1\cdots\chi_\ell$), $K_j=F_j(i)$, $t=\lfloor(\ell-1)^2/100\rfloor$ split $q_b\equiv 1\,(4)$, $k_j=1$ | $\delta = \gamma/(4B) > 0$ (**inexplicit**) | Human-verified by 9 mathematicians (`2605.20695`) |
| **Remarks Paper** (`arXiv:2605.20695`, `19 pp`) | `2026-05-20` | Same power gain | **Pro-2** over $Q=\mathbb{Q}(\sqrt{\prod_{q\in T}q})$, $T=\{3,5,7,11,13,17\}$, single split prime $S=\{101,\infty\}$, $r=510{,}510$, $k=\lceil 18r^3/\pi\rceil-1$ | $\delta \approx 6.24\times 10^{-38}$ (explicit) | Published preprint; also Prop 2.3 ($\infty$ split primes) |
| **Will Sawin** (`arXiv:2605.20579`) | `2026-05-20` | $\nu(n) \ge n^{1.014114}/C$ for arb. large $n$ | **Pro-2** over $Q$, $\#T=13$, $\#S_\mathbb{Q}=22$ (ramified/inert allowed!), $k(p)\in[6,50]$, $R=72$, ideal + prob. ratio | $\delta = 0.014114428678\ldots$ (abstract `>1.014`) | Preprint + independently re-verified by Emmerich Python script |
| **Emmerich / Cordella** (`arXiv:2606.03419v5`, GitHub) | `2026-06-02` / `06-04` | Same Sawin criterion, optimized integer params | `#T=13` IES+recomb (`R=66.72416`); `#T=67`, `#S_\mathbb{Q}=1021`, `R=33.066458`, budget `1089<=1089` | `0.0152628688...` (`#T=13`); **`0.0311853344...`** (`#T=67`) | Python `Decimal(90)` cert scripts (`passed=True`); interval-arith review noted open |
| **L. Alpöge** (`kim-em/erdos-unit-distance` + `-comparator`) | `2026` (pushed `2026-12-19`) | **Weaker literal negation:** $\forall C,N,\exists n\ge N: \nu(n)>n^{1+C/\log\log n}$ | **Elementary multiquadratic CM** $K_g=\mathbb{Q}(\sqrt{-4},\sqrt{-q_1},\dots,\sqrt{-q_{g-1}})$, $q_j\equiv 3\,(4)$, $g=\lfloor B\log t\rfloor$ (**NO** GS tower!) | Beats $n^{1+C/\log\log n}$ for every $C$, **NOT** $n^{1+\delta}$ | **Complete Lean 4 + `lake comparator`**, `[propext, Classical.choice, Quot.sound]`, `0 sorry` |
| **`logical-intelligence/erdos-unit-distance`** (Lean `4.29.1`) | `2026-05-28` | OpenAI power-gain theorem `main_theorem` | OpenAI pro-3 tower + algebraic Chebotarev proof (Schur prime divisors + Kummer–Dedekind) | $\exists \delta > 0$ (inexplicit) | **Conditional Lean 4** (`lake build` + `leanchecker`): 2 explicit hypotheses (`Assumptions.lean`); 3 intermediate hyps discharged internally |
| **Complementary UPPER bound: `openai/math #167`** | `2026-09-23` | $\exists C>0, 1\le \beta < 4/3: \nu(n)\le C n^\beta$ (+ weak pinned distances) | Separate preprint (PDF `619,610 B` in `openai/math/preprints/`) | Breaks `4/3` upper bound (`β < 4/3`) | Linked Lean comparator `PlanarUnitDistances.lean` (`PinnedDistances.lean` separate) — **not locally replayed** |

---

## 2. Exact Constructions, Equations, Coordinates, Numbers & Bounds

### 2.1 Original OpenAI Proof (`unit-distance-proof.pdf`)
- **Admissible Datum (Def 2.1):** Totally real $L$ of degree $f=[L:\mathbb{Q}]$, CM field $K=L(i)$ with conjugation $c$, distinct primes $q_1,\dots,q_t \equiv 1 \pmod 4$ splitting completely in $L$, $Q=\prod_{b=1}^t q_b$, denominator $D=Q^2$. Each $q_b$ gives $f$ primes $\mathfrak{q}$ of $L$, each splitting into conjugate pair $\{\mathfrak{P}_s, c\mathfrak{P}_s\}$ in $K$ ($m=tf$ pairs total).
- **Norm-1 Set Construction (Prop 2.2):** For every $\varepsilon = (\varepsilon_s)\in\{0,1\}^m$, set
  $$A_\varepsilon = \prod_{\varepsilon_s=1}\mathfrak{P}_s \prod_{\varepsilon_s=0} c\mathfrak{P}_s.$$
  By class-group pigeonhole over $\operatorname{Cl}(K)$, some fibre has size $\ge 2^{tf}/h(K)$. Fix $\eta$ in the fibre; for each $\varepsilon$ in the fibre choose $\alpha_\varepsilon\in K^\times$ with $(\alpha_\varepsilon)=A_\varepsilon A_\eta^{-1}$ and define
  $$u_\varepsilon = \alpha_\varepsilon / c(\alpha_\varepsilon).$$
  Properties:
  1. $N_{K/L}(u_\varepsilon) = u_\varepsilon c(u_\varepsilon) = 1 \implies |\sigma(u_\varepsilon)| = 1$ for **every** complex embedding $\sigma:K\hookrightarrow\mathbb{C}$ (since $L$ is totally real, $\sigma(c(\alpha)) = \overline{\sigma(\alpha)}$).
  2. Principal ideal $(u_\varepsilon) = (A_\varepsilon A_\eta^{-1}) / c(A_\varepsilon A_\eta^{-1})$, valuations $v_{\mathfrak{P}_s}(u_\varepsilon) = 2(\varepsilon_s-\eta_s) \in \{-2,0,2\}$, $v_{c\mathfrak{P}_s}(u_\varepsilon) = -2(\varepsilon_s-\eta_s)$. Hence distinct $\varepsilon$ give distinct $u_\varepsilon$, and $Q^2 u_\varepsilon \in \mathcal{O}_K \implies U \subset Q^{-2}\mathcal{O}_K = D^{-1}\mathcal{O}_K$.
  3. If $h(K) \le H^f$, then $|U| \ge 2^{tf}/h(K) \ge e^{\gamma f}$ with $\gamma := t\log 2 - \log H$.
- **Minkowski Embedding, Haar Unfolding & Projection (§2.1–2.2, Lemmas 2.4–2.6):**
  - Pick one embedding $\sigma_r:K\hookrightarrow\mathbb{C}$ from each conjugate pair ($r=1,\dots,f$); map $\Phi(x)=(\sigma_1(x),\dots,\sigma_f(x))\in V=\mathbb{C}^f$; lattice $\Lambda = \Phi(D^{-1}\mathcal{O}_K)$.
  - Window = polydisc $B_R = \{z\in\mathbb{C}^f : \|z\|_\infty = \max_r |z_r| \le R\}$, $R > 1/2$. Let $b(R)=\pi R^2$, $a(R)=$ overlap area of two radius-$R$ discs at centre distance $1$, $\rho_R = a(R)/b(R) \to 1$ as $R\to\infty$.
  - Coset $X_a = (a+\Lambda)\cap B_R$, $N_a=|X_a|$, $E_a = \#\{(x,x')\in X_a^2 : x'-x \in U\}$. Haar torus-averaging unfolding on $V/\Lambda$:
    $$\mathbb{E}_a[N_a] = \frac{b(R)^f}{\operatorname{covol}(\Lambda)}, \qquad \mathbb{E}_a[E_a] = \frac{|U|\,a(R)^f}{\operatorname{covol}(\Lambda)} = |U|\,\rho_R^f\,\mathbb{E}_a[N_a].$$
  - Pick $R$ with $\log \rho_R > -\gamma/2$. Then some nonempty coset $X=X_a$ obeys $E_a \ge e^{\gamma f/2}|X|$.
  - Project $X$ via $\pi_1:\mathbb{C}^f\to\mathbb{C}$ ($z\mapsto z_1$). **Injective** on any coset of $\Lambda$ because $\sigma_1(\beta)=0 \implies \beta=0$ for $\beta\in\mathcal{O}_K$. Gives planar set $P=\pi_1(X)\subset\mathbb{C}\cong\mathbb{R}^2$ with $|P|=|X|$ and
    $$\nu(P) \ge \tfrac12 e^{\gamma f/2} |P|.$$
  - **Sup-norm packing bound (Lemma 2.6):** For $0\ne \beta\in\mathcal{O}_K$, $\prod_{r=1}^f |\sigma_r(D^{-1}\beta)| = D^{-f}|N_{K/\mathbb{Q}}(\beta)|^{1/2} \ge D^{-f}$, so some coordinate has modulus $\ge D^{-1}$. Disjoint open polydiscs of radius $D^{-1}/2$ inside $B_{R+D^{-1}/2}$ give:
    $$n = |P| \le (1+2RD)^{2f} \le (4RD)^{2f} = e^{Bf}, \qquad B := 2\log(4RD).$$
  - Since $e^{\gamma f/2} n \le E_a \le n^2$, $n \ge e^{\gamma f/2} \to \infty$, and $f \ge (\log n)/B$ yields $\nu(P) \ge \tfrac12 n^{1+\gamma/(2B)} \ge n^{1+\delta}$ for large $j$, with **$\delta = \gamma/(4B) > 0$**.
- **Field Tower (Prop 3.2–3.8, Hajir–Maire / HMR method):**
  - Let $r_1,\dots,r_\ell$ be the first $\ell$ primes $\equiv 1 \pmod 3$. Let $L_i$ be the cyclic cubic subfield of $\mathbb{Q}(\zeta_{r_i})$, $M = L_1\cdots L_\ell$ ($\operatorname{Gal}(M/\mathbb{Q})\cong (\mathbb{Z}/3\mathbb{Z})^\ell$), $D_0 = \prod r_i$. Let $F\subset M$ be cut out by product character $\chi = \chi_1\cdots\chi_\ell$.
  - Conductor–discriminant formula: $|D_F| = D_0^2$, $|D_M| = D_0^{2\cdot 3^{\ell-1}} = |D_F|^{[M:F]} \implies \mathfrak{d}_{M/F} = \mathcal{O}_F$, so $M/F$ is **everywhere unramified**, totally real, $\operatorname{Gal}(M/F)\cong (\mathbb{Z}/3\mathbb{Z})^{\ell-1}$.
  - For $G = \operatorname{Gal}(F^{\mathrm{ur},3}/F)$: $d(G) \ge \ell - 1$; $\zeta_3\notin F$ (totally real) $\implies$ Shafarevich `[Sha63/66, NSW08]` gives $r(G) \le d(G) + C_0$; $\log\operatorname{rd}(F) = \frac{2}{3}\log D_0 = O(\ell\log\ell)$.
  - Put $d=d(G)$, $t = \lfloor(\ell-1)^2/100\rfloor$. By Chebotarev on the normal closure of $E(i)/\mathbb{Q}$ ($E/F$ = Frattini quotient $G/\Phi(G)$), pick distinct $q_1,\dots,q_t\nmid 3D_0$ splitting completely in $\widetilde{E(i)}$. Then $q_b\equiv 1\,(4)$, $q_b$ splits completely in $F$, and all $k=3t$ Frobenius representatives $\sigma_v$ lie in $\Phi(G)$.
  - Quotient $\overline{G} = G / \langle\!\langle \sigma_v \rangle\!\rangle$: by Burnside/Frattini, $d(\overline{G})=d$, while $r(\overline{G}) \le r(G) + 3t \le d + C_0 + \frac{3}{100}d^2 < d^2/4$ for large $\ell$. By **Golod–Shafarevich** (`r > d^2/4` for finite nontrivial pro-$p$ groups), $\overline{G}$ is **infinite**.
  - Descending open normal subgroups give $F=F_0\subset F_1\subset F_2\subset\cdots$, all totally real (odd $3$-power degree prevents real$\to$complex ramification), $\operatorname{rd}(F_j)=\operatorname{rd}(F)$, every $q_b$ splits completely in every $F_j$, $f_j=[F_j:\mathbb{Q}]\to\infty$.
  - $K_j = F_j(i)$ has $\mathfrak{d}_{K_j/F_j}\mid 4\mathcal{O}_{F_j} \implies \operatorname{rd}(K_j) \le 2\operatorname{rd}(F)$. Minkowski class-number bound (Prop 3.7): $h(K_j) \le \max\{2,\operatorname{rd}(K_j)\}^{C_{\mathrm{class}}[K_j:\mathbb{Q}]} = H_\ell^{f_j}$ with $\log H_\ell = O(\ell\log\ell)$.
  - Since $t \ge (\ell-1)^2/200$ grows quadratically while $\log H_\ell = O(\ell\log\ell)$, $\gamma = t\log 2 - \log H_\ell > 0$ for large $\ell$.
- **CoT Forensic Highlights (`unit-distance-cot.pdf`, `125 pp`, `7,527 L`, `525,523 chars`):**
  - `L314`: *"Maybe that enormous degree is not just an annoyance but a source of possible counterexamples. Number fields deserve a closer look."*
  - `L2315` (the key pivot noted by Arul Shankar): *"Suppose optimistically that $K$ is a high-degree CM field in which a fixed rational prime $p$ splits completely into principal prime ideals..."* (initially imagined $p=2,5$ would beat $n^{4/3}$, then noticed class-field-tower existence is the obstruction).
  - `L7202–7203` (why $p=3$ over $p=2$): *"The $p=2$ arithmetic retains real-place language, narrow class groups, possible Wang-type nuisances, and softened relation-rank constants. Try changing the tower prime instead. Take $p=3$."*
  - Note from Daniel Litt & Melanie Matchett Wood (`remarks.pdf`): the CoT likely drew on Hajir–Maire–Ramakrishna `[HM01, HMR21]` and Ellenberg–Venkatesh `[EV07]`, which were not cited in the raw autonomous output (explicitly flagged in `remarks.pdf` §1.2–1.3, §10–11).

### 2.2 Companion Remarks (`arXiv:2605.20695`) — Pro-2 Simplification
- **Key simplifications:** (1) Generalized Lemma 2.2 accepts $Q = \prod_{j=1}^s (\mathfrak{P}_j \overline{\mathfrak{P}_j})^{k_j}$ with arbitrary exponents $k_j \ge 1$ $\implies |U| \ge \prod_j(k_j+1)/h(K)$, $Q^{-2} \subseteq D^{-1}\mathcal{O}_K$; (2) **Single rational prime** $p=101$ with large $k$ (due to Will Sawin); (3) **Pro-2** tower $G_S^T$ unramified outside $T$ and completely split at $S$:
  $$T = \{3,5,7,11,13,17\},\quad S = \{101, \infty\},\quad L_T = \mathbb{Q}(\sqrt{5},\sqrt{13},\sqrt{17},\sqrt{21},\sqrt{33}),$$
  giving $d(G_S^T) = 5$, $r(G_S^T) \le 6 \le 5^2/4 = 6.25$ (infinite!).
- **Explicit bound (Remarks Eq. 2.2):** $r = 2\cdot 3\cdot 5\cdot 7\cdot 11\cdot 13\cdot 17 = 510{,}510$, $v = r/2$, $\delta_{\mathrm{sep}} = 101^{-2\lceil 18r^3/\pi\rceil}$, $u = \lceil 18r^3/\pi\rceil r^{-2}$, $h_K \le |\operatorname{Disc} K|$ (citing Borel–Prasad `[7, p.143,(7)]`):
  $$\sup_{R\ge 2}\frac{\log(u\pi R^2/(4v\delta_{\mathrm{sep}}^2))}{\log(9R^2/\delta_{\mathrm{sep}}^2)} = 1 + \frac{\log(u\pi/(36v))}{\log(36/\delta_{\mathrm{sep}}^2)} \approx 1 + 6.24\times 10^{-38}.$$
- **Prop 2.3 (cf. `[HMR21]`):** There exists an infinite totally real tower of bounded root discriminant with **infinitely many** completely split primes $q \equiv 1 \pmod 4$ (apply Chebotarev to $F(i)$ instead of $F$ at each step).

### 2.3 Will Sawin Explicit Bound (`arXiv:2605.20579`)
- **Theorem 1:** For arbitrarily large $n$, $\exists U\subset\mathbb{R}^2$ with $\#U=n$ and $\#\{(v_1,v_2)\in U : |v_1-v_2|=1\} \ge n^{1.014114}/C$.
- **Four sharper moves vs OpenAI:** (1) Lemma 2 bounds the *ratio* $\#\text{pairs}/\#U \ge (1-1/R)^{2d}M$ with $\#U \le (2R/\rho + 1)^{2d}$; (2) works with an ideal $I$ instead of $\mathcal{O}_K$; (3) drops requirement that primes in $F$ split over $\mathbb{Q}$ (allows ramified $e(p)=2$ and inert $f(p)\le 2$ primes, dramatically lowering prime norms!); (4) optimizes integer multiplicities $k(p) = \lfloor (p^{1/t}-1)^{-1}\rfloor$ and $R=2t+1$.
- **Master formula (Sawin Eq. 11):** Subject to $\#T$ odd primes with odd count $\equiv 3\,(4)$, each $p\in S_\mathbb{Q}$ either $\equiv 1\,(4)$ or inert in $\mathbb{Q}(\sqrt{q})$ for some $q\in T$, no $p\in S_\mathbb{Q}$ split in $Q=\mathbb{Q}(\sqrt{\prod_{q\in T}q})$, and GS budget $\#T + \#S_\mathbb{Q} + 1 \le (\#T-1)^2/4$ (ineq. 9):
  $$\delta = \frac{\log(1-\frac1R) + \frac12\log(\frac{2\pi}{e}) + \sum_{p\in S_\mathbb{Q}} \frac{1}{4e(p)}\log(k(p)+1) - \frac18\log(4\prod_{q\in T}q) - \frac12\log\log\sqrt{4\prod_{q\in T}q}}{\log\!\left(2R\prod_{p\in S_\mathbb{Q}} p^{k(p)/(2e(p))} + 1\right)}.$$
- **Exact Sawin Certificate (`D = 6,541,380,665,835,015`, budget `36 <= 36`, `R = 72`, `t = 35.5`):**
  - $T = \{3,5,7,11,13,17,19,23,29,31,37,41,43\}$ (`#T = 13`, 7 are $\equiv 3\,(4)$).
  - $S_\mathbb{Q} = \{2,3,5,7,11,13,17,19,23,29,\; 47,71,79,97,101,107,109,139,151,163,167,179\}$ (`#S_\mathbb{Q}=22`: first 10 ramified, last 12 inert in $Q$).
  - $k(2)=50, k(3)=31, k(5)=21, k(7)=17, k(11)=14, k(13)=13, k(17)=12, k(19)=11, k(23)=k(29)=10, k(47)=8, k(71..109)=7, k(139..179)=6$.
  - Numerator $= 3.8822\ldots$, Denominator $= 275.055\ldots$, **$\delta = 0.014114428678498238894\ldots$**.

### 2.4 Emmerich & Cordella Optimized Certificates (`arXiv:2606.03419v5`, GitHub verified TXT)
- `#T=13` greedy (`R=66.72240803`): `delta = 0.0151718056372132585...` (`passed=True`, `36<=36`).
- `#T=13` Rudolph integer ES (`R=66.72416`): `delta = 0.0152616610684192942...` (`passed=True`).
- `#T=13` Rudolph integer ES + discrete recomb (`R=66.72416`, `S_Q = {2,3,5,47,71,79,97,101,107,109,139,151,163,167,179,191,211,223,239,241,251,263}`): **`delta = 0.0152628688170071917...`** (`> n^{1.0152}`).
- **Cordella–Emmerich enlarged-`T` (`#T=67`, `#S_Q=1021`, `R=33.066458`, `budget = 1089 <= 1089`, `split_count=0`):** **`delta = 0.031185334443176590595661...`** (`> n^{1.031}`).
- Secondary note in `arXiv:2606.03419v5` abstract: MathOverflow threads report `δ > 0.035` and `δ > 0.036` (some with modified constraint systems; not locally re-verified — tagged `N0`).

### 2.5 L. Alpöge Elementary Multiquadratic Variant (`kim-em/erdos-unit-distance`)
- $g := \lfloor B(t)\log t \rfloor$ with $B(t)\to\infty$, $B=o(t/(\log t)^2)$, so $g\log g = o(t)$.
- $K = \mathbb{Q}(\sqrt{-4}, \sqrt{-q_1}, \dots, \sqrt{-q_{g-1}})$ ($q_j$ = $j$-th prime $\equiv 3\,(4)$, degree $2^g$), $m = \prod_{i\le t} p_i$ ($p_i\equiv 1\,(4)$).
- $\log|d_K| \ll 2^g g\log g \implies \log h_K \ll 2^g g\log g = o(t\cdot 2^g)$, yielding $2^{t\cdot 2^{g-1}}$ ideals over $m$, beating $n^{1+C/\log\log n}$ for every fixed $C>0$ without class field towers, using `PrimeNumberTheoremAnd` (`chebyshev_asymptotic_pnt`) and `FormalFrontier/TauCeti`.

---

## 3. Nested Depth 0 -> 1 -> 2 Link DAG, Branches, PRs & Author Graph (`SOP-9/10/18`)

```mermaid
flowchart TD
  P0["Depth 0: openai.com/index/model-disproves-discrete-geometry-conjecture (2026-05-20)"]
  P0 --> D1A["Depth 1: cdn.openai.com/.../unit-distance-proof.pdf (18 pp)"]
  P0 --> D1B["Depth 1: cdn.openai.com/.../unit-distance-remarks.pdf (19 pp)"]
  P0 --> D1C["Depth 1: cdn.openai.com/.../unit-distance-cot.pdf (125 pp)"]
  D1B --> D2A["Depth 2: arXiv:2605.20695 (Alon-Bloom-Gowers-Litt-Sawin-Shankar-Tsimerman-Wang-Wood)"]
  D1B --> D2B["Depth 2: arXiv:2605.20579 (Will Sawin, delta=0.014114)"]
  D1B --> D2C["Depth 2: erdosproblems.com/90 ($500 prize)"]
  D2B --> D2D["Depth 2: arXiv:2606.03419v5 (Emmerich, 0.015263 / Cordella 0.031185)"]
  D2B --> D2E["Depth 2: arXiv:2606.27352 (Bhattacharya-Goenka, finite patterns Omega_S(n^{1+delta_S}))"]
  D2D --> R1["emmerichmtm/UnitDistanceProblemOptimizationOfSawinsLowerBound"]
  R1 --> AG1["Author-graph (SOP-10): emmerichmtm/PCGA-Riesz (arXiv:2611.13600)"]
  R1 --> AG2["Author-graph: emmerichmtm/Hypervolume-Klee-Permanent"]
  D1A --> R2["logical-intelligence/erdos-unit-distance (Lean 4.29.1, conditional)"]
  D2C --> R3["kim-em/erdos-unit-distance (Lean 4, Alpoge weaker negation)"]
  R3 --> R4["kim-em/erdos-unit-distance-comparator (lake comparator)"]
  D2B --> R5["geometric-systems/erdos-unit-distance (Rust/Python finite Section 2)"]
  P0 --> R6["openai/math #167 (2026-09-23, upper bound O(n^{4/3-delta})!)"]
```

### GitHub Branches, Open PRs & Author Public Repos (`SOP-9`, `SOP-10`, verified `2026-12-26`)
| Repo | License | Default / Non-main Branches | Open PRs | Key Notes / Author-Graph Siblings |
|---|---|---|---|---|
| `kim-em/erdos-unit-distance` | `Apache-2.0` | `master`; `bump-toolchain-v4.32.2`, `bump-toolchain-v4.37.1`, `feat/tauceti-migration` (0 ahead / 6 behind) | **PR `#3`** (`add-comparator`, by `Mantissagithub`, 2026-11-29) | Pushed `2026-12-19`. Siblings: `TauCeti`, `hex-dev`, `lean-verified-c-compiler`, `lvcc-nauty-proofs` |
| `kim-em/erdos-unit-distance-comparator` | `Apache-2.0` | `master`; `bump-toolchain-v4.32.2`, `bump-toolchain-v4.37.1`, `palomar-live-classification-test` | None | Pushed `2026-12-19`; `bwrap` sandbox `Challenge.lean` Mathlib-only replay |
| `logical-intelligence/erdos-unit-distance` | `NOASSERTION` | `main` only | None | Pushed `2026-05-28`; `16` stars; `nanoda_config.json` + `leanchecker`. Siblings: `LeanCollisionRank`, `cayley-adj3`, `ArkLib` |
| `geometric-systems/erdos-unit-distance` | `Apache-2.0` | `main` only | None | Pushed `2026-05-27`; finite Sec-2 multiquadratic Rust+Python certs (NOT tower proof). Siblings: `mrna-geometry-lab`, `unit-distance-pattern-browser` |
| `emmerichmtm/UnitDistanceProblemOptimizationOfSawinsLowerBound` | None | `main`; `Cordella-Example` (0 ahead / 6 behind) | None | Pushed `2026-06-05`; dep-free Python certs. **Notable sibling (`SOP-10`):** `PCGA-Riesz` (`arXiv:2611.13600`, inverse-square Riesz energy on numeral domains, pushed `2026-12-02`!), `Hypervolume-Klee-Permanent` |
| `openai/math` | `Apache-2.0` | `main` only | None | `22,051` stars, pushed `2026-12-20`. **`#167`** breaks $O(n^{4/3})$; **`#090`** proves triangular-lattice optimality for Riesz/Coulomb/log energies! (Erdős `#90` unit-distance *lower bound* is NOT in `CONTENTS.md`.) |

**Notable nested classical references cited in `remarks.pdf`:** `[EV07]` Ellenberg–Venkatesh (class-group torsion pigeonhole), `[HM01]` Hajir–Maire, `[HMR21]` Hajir–Maire–Ramakrishna (cutting towers), `[GS64/65]` Golod–Shafarevich, `[Sha63/66]` Shafarevich, `[LT87]` Litsyn–Tsfasman (sphere packings from class field towers), `[Len86]` Lenstra (codes from number fields), `[Ven13]` Venkatesh (high-dim sphere packings), `[Kop21]` Kopp (SIC-POVMs & Stark conjectures), `[AVW25]` Akhtari–Vaaler–Widmer (`arXiv:2507.10387`, norm-1 CM equidistribution), `[May26]` Maynard (sums of 3 cubes).

---

## 4. Stage A -> B Operator Stripping & Epistemic RAG Interposition (`SOP-19`)

**Stage A (Domain labels stripped) -> Stage B (Bare mathematical operators):**
1. **Extremal norm-level-set incidence maximization:** maximize $\#\{(x,y)\in P^2 : \|x-y\| = 1\}$ under $|P|=n$, breaking divisor-class $n^{1+c/\log\log n}$ to $n^{1+\delta}$ (and upper bound $\beta < 4/3$).
2. **Tower-rank vs discriminant tradeoff:** infinite quotient $G/\langle\!\langle \sigma_v \rangle\!\rangle$ of pro-$p$ Galois group with Burnside generator rank $d(\overline{G})=d(G)$, linear relation rank $r(G)\le d(G)+C_0$, added Frattini relations $k \ll d^2/4$ (Golod–Shafarevich survival $r(\overline{G}) \le d^2/4$), preserving constant root discriminant $\operatorname{rd}(F_j) = |D_{F_j}|^{1/f_j}$.
3. **Pigeonhole on involutive quotient of multiplicative ideal monoid:** $\{0,1\}^{tf}$ (or $\prod (k_j+1)$) conjugate-pair selections $\to$ class-group fibre $\ge N_{\mathrm{comb}}/h(K)$ $\to$ ratio $u=\alpha/c(\alpha)$ lies on **Shilov poly-torus** $\mathbb{T}^f = \{z\in\mathbb{C}^f:|z_r|=1\}$ inside bounded-denominator lattice $D^{-1}\mathcal{O}_K$.
4. **Haar unfolding + injective coordinate projection + $\ell_\infty$ packing:** $\mathbb{E}_a[E_a] = |U|\rho_R^f \mathbb{E}_a[N_a]$; projection $\pi_1:\Lambda\hookrightarrow\mathbb{C}$ injective by field embedding; norm product formula forces $\ell_\infty$ minimum distance $\ge D^{-1} \implies |P|\le (4RD)^{2f}$.
5. **Dual obstruction (`Remarks §7`):** replacing multiplicative prime factor $P$ by Euler-product factor $(1 + N(P)^{-1})$ (inert primes in distinct distances / $L(1,\chi_{\alpha\Delta_Q})$ in $\mathbb{R}^3$) collapses exponential advantage below discriminant cost $\sqrt{\Delta_K}/\sqrt{\Delta_F}$.
6. **Discrete nonlinear integer certification:** maximize rational ratio $\delta(T, S_\mathbb{Q}, k, R)$ subject to quadratic budget constraint $\#T + \#S_\mathbb{Q} + 1 \le (\#T-1)^2/4$ and finite quadratic-character admissibility predicates.

**Exact `portal_ingest_interpose.py` output (`pillars_hit = 3 / 7`, `rag_available = true`, `law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):**
- **Pillars HIT:**
  - `pure_math_formal` (`score=3`, primitives: `spectral_inertia_duality`, `formal_lean_certificate`, `asymptotic_complexity_constructivity`; archive: `track-s204-gemma4-farkas`, `track-s21h-point-charges-lean-compiler`, `track-s105-dual-chow-matroid-tomography`, `track-s21d-point-charges-n7-n8-frontier`).
  - `optimization_quantization` (`score=2`, primitive: `convex_covering_packing` [`lattice`, `packing`]; archive: `track-s77-mellin-glu-wsp-quantization-tomography`, `track-s31`, `track-s67`, `track-s175d`).
  - `historical_heritage` (`score=1`, primitive: `classical_exact_operators` [`divisor`]; archive: `track-s164-fourier-mux-holosphere-v5`, `track-s138`, `Foundation-0/bayt-al-hikma`, `portal:P095`).
- **Pillars NOT hit (0/4):** `architecture_silicon`, `bio_connectome`, `physical_engineering`, `verification_swarm` (confirm `N/A` unless deeper primitive found).
- **Top 8 `EXACT_OPERATOR_VERIFIED` RAG hits (candidate pointers only; Law-5 verified below):**
  1. `track:track-s17-zone-canon-sylvester-inertia` (`rrf=4/37`, `ppr=1531/500000`)
  2. `track:track-s19a-torus-activity-tomography` (`rrf=4/41`, `ppr=659/250000`)
  3. `track:track-s146-epistemic-rag-graph` (`rrf=2/21`, `ppr=327/125000`)
  4. `track:track-s90-heritage-exact-operators-lean4` (`rrf=4/43`, `ppr=1181/500000`)
  5. `track:track-s197-morpho-cosmic-atlas` (`rrf=1/11`, `ppr=1177/500000`)
  6. `track:track-s19b-torus-content-weaving` (`rrf=4/45`, `ppr=2349/1000000`)
  7. `track:track-s35-geometric-algorithmic-lineage` (`rrf=4/47`, `ppr=1093/500000`)
  8. `track:track-s149-cave-expedition-historical-theorems` (`rrf=2/25`, `ppr=513/250000`)

*(Note: RAG hits `s17`, `s19a/b`, `s146`, `s197`, `s149` are lexical/graph-neighbourhood recalls on words like "torus" / "lattice" / "Lean 4"; below we audit genuine operator matches vs lookalikes strictly under Law 5!)*

---

## 5. Exact-Operator Convergence & Obstruction Audit Against Our Active Work (Law 5)

| Our Target | Classification | Exact Shared Operator or Concrete Obstruction | Local Grounding |
|---|---|---|---|
| **`Foundation-0/continuum`: `2I` 120-pt 11-design, `2T` 24-pt 5-design, octahedron `N=6` 3-design** | `PARTIAL_OPERATOR_OVERLAP` + **Fixed-vs-Growing-Degree Obstruction** | Both construct finite subsets of a **norm-1 multiplicative algebraic group** over a totally real base field (`2I` = 120 unit icosians over $\mathbb{Q}(\sqrt{5})$, `2I\cup\varphi\cdot 2I = \Phi(E_8)`; `2T` = 24 Hurwitz units over $\mathbb{Q}$; OpenAI = $u=\alpha/c(\alpha)\in U\subset D^{-1}\mathcal{O}_{K_j}$ on $\mathbb{T}^{f_j}$). **Obstruction (Sawin §7):** fixed-degree rings ($\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{5})$, $\mathbb{H}$) optimize *spherical $t$-design moment isotropy* ($t=11,5,3$) and **cannot** beat $n^{1+o(1)}$ for planar unit distances (Dedekind-zeta oscillations drown class-number terms); OpenAI sacrifices $t$-design isotropy and lets $[L_j:\mathbb{Q}]=f_j\to\infty$! | `phi_keystone/LPI356_PHI_RECEIPT.md` (F4), `verify_phi_keystone.py` (`L853-868`), `continuum#97` |
| **`SiliQuant` / `HoloSphere`: $E_8$, $A_{16}$, $\Lambda_{16}$ (`BW16`), $\Lambda_{24}$ (`Leech24`), packing/covering dichotomy** | **`EXACT_OPERATOR_SUBCLASS`** ($\ell_\infty$ Shilov-torus vs $\ell_2$ Voronoi!) + **Tower Link** | OpenAI Lemma 2.6 **is** a lattice packing proof in $\mathbb{C}^{f_j}$ ($\ell_\infty$ min-distance $\ge D^{-1}$ from product formula $|N_{K/\mathbb{Q}}(\beta)|\ge 1$, giving $|X|\le (4RD)^{2f}$); AND `remarks.pdf §1.3` explicitly links the *exact same* Golod–Shafarevich tower lattices to **Litsyn–Tsfasman (1987)**, **Lenstra (1986)**, **Venkatesh (2013)** high-dim sphere packings & coding theory. **Difference:** `SiliQuant`/`HoloSphere` optimize $\ell_2$ Voronoi second moment / covering radius / kissing number at fixed $d\in\{8,16,24\}$ (`0/945,280` `A_16` errors), NOT $\ell_\infty$ Shilov-torus unit-vector count $|U_\Lambda|$ as $f\to\infty$. **Concrete `N0` transfer hypothesis:** phase-only / constant-modulus algebraic codebooks $(S^1)^f \cap D^{-1}\mathcal{O}_K$ for unitary/RoPE quantization (kill gate: compare MSE/covering vs `FWHT_256`, `2I`/`2T`, `E_8`, `A_{16}` at $2f\in\{8,16,24\}$). | `check_013_bw16_leech24.py`, `siliquant-s47-hamming-construction-a/README.md`, `pi-packing-covering-dichotomy/` |
| **`Foundation-0/quotient-lp-bounds`: exact-$\mathbb{Q}$ Farkas / Delsarte certificates** | `TOOLING_TRANSFER` (`NO` algebraic iso to GS tower) | OpenAI/Sawin/Emmerich expose a **finite exact-arithmetic certificate problem** (`#T + #S_Q + 1 <= (#T-1)^2/4`, Kronecker symbols, integer `k(p)`, rational `R`, lower-bounding $\delta$ in Eq. 11). Emmerich `README.md` explicitly flags interval-arithmetic review as open. Our zero-float `fractions.Fraction` + dual/independent verifier + pure-`Init` Lean certificate stack (`quotient-lp-bounds`, `exact_farkas_delsarte_bench`) can certify Cordella's `#T=67`, $\delta>0.031185$ rigorously in exact $\mathbb{Q}$ interval bounds (`N0` candidate strike!). | `quotient-lp-bounds-exact-farkas-delsarte/PROOF.md`, `emmerichmtm/README.md` |
| **`Foundation-0/math0`: Erdős `#36` successive LP (`#2929`) & `Bapat–Gurvits` (`#2800`, `math0#343`)** | `STRUCTURAL_ANALOGY_ONLY` (`NO_FORCED_BRIDGE`) | Both `#2929` and OpenAI/Sawin produce falsifiable combinatorial/extremal certificates, and `Bapat–Gurvits` lower-bounds PSD permanent/mixed discriminant by $\exp(V/39)$ (vs Haar overlap ratio $\rho_R^f$). **No** typed morphism connects additive-shift reflected-pair LP polytopes (Erdős 36) or doubly-stochastic PSD variance (Bapat–Gurvits) to pro-$p$ class-field towers. Reject any Law-5 smuggling! | `PR2929_PR2924_DELTA.md`, `LPI355_UNLOCKS_RECEIPT.md` |
| **`Foundation-0/point-charges`: Thomson `N=6` octahedron & Maxwell charges (`S21h`)** | `NO_FORCED_BRIDGE` (**Meta-portal match to `openai/math #090` + `PCGA-Riesz`!**) | Zero operator map between Coulomb critical-point counts (ABK 5-charge bipyramid 24 equilibria, `S21h`) and unit-distance pairs. **However**, two live sibling discoveries emerged: (1) `openai/math #090` (triangular lattice optimality for Riesz/Coulomb/log energies, Lean comparator-linked); (2) `emmerichmtm/PCGA-Riesz` (`arXiv:2611.13600`, inverse-square Riesz subset selection, rational certificates!). Route both to a separate portal intake! | `point-charges-s21h-lean-cert/README.md`, `emmerichmtm/PCGA-Riesz` |
| **`Foundation-0/bayt-al-hikma` (`SOP-16`)** | `N0` historical context | Factorization into sums of two squares (`r_2(m)`) and classical divisor functions connect historically to Gaussian/Brahmagupta–Fibonacci composition; **zero** claim of class-field-tower precedent (Law 5). | `remarks.pdf §1.3` |

---

## 6. `SOP-27` Retrodictive Recursive "Why?" Peel Hooks & Next Strikes

1. **Why did Erdős #90 fall after 80 years without any new geometric incidence lemma?**
   - *Layer 1:* Because human intuition held **dimension fixed** ($\mathbb{R}^2$, $\mathbb{Z}[i]$) and varied the primes $p_i \to \infty$, which reproduces $n^{1+c/\log\log n}$ (and Sawin §7 confirms fixed-degree CM fields $K$ give zero asymptotic hint).
   - *Layer 2:* **Why does lifting $\mathbb{R}^2$ to $\mathbb{C}^f$ with $f\to\infty$ still preserve planar unit distances?** Because a **field embedding** $\sigma_1:K\hookrightarrow\mathbb{C}$ is an injective additive homomorphism from a high-rank lattice $\Lambda\subset\mathbb{C}^f$ into $\mathbb{R}^2$ that forgets all $f-1$ "hidden" coordinates — and the CM involution forces $|\sigma_1(u)|=1 \iff |\sigma_r(u)|=1\ \forall r$!
   - *Layer 3 (`Why?` onto our own synthesis!):* **Where else do our fixed-dimension problems (`SiliQuant`, `HoloSphere`, `math0` discrete geometry) hide an unused "high-degree lift + injective projection + involution-locked norm"?**
     - *Concrete test (kill gate!):* Test whether `D^{-1}\mathcal{O}_K` norm-1 elements in a **small explicit multiquadratic CM field** ($K_g$, $g=2,3,4$, e.g. `geometric-systems` $K=\mathbb{Q}(i,\sqrt{5},\sqrt{17})$) give a constant-modulus phase codebook on $(S^1)^f$ beating naive DFT/FWHT or random unit-torus quantization at matched bit-rate and $\ell_\infty$ gap; **kill** if covering radius / MSE is worse than `E_8`/`A_{16}` or if cardinality/bit-cost exceeds `FWHT`.
2. **Why did the dual problems (distinct distances & $\mathbb{R}^3$ unit distances) resist the exact same lift?**
   - *Bedrock check:* In unit distances, each split prime multiplies $|U|$ by $P$ (factor $2$ per conjugate pair $\implies e^{\gamma f}$). In distinct distances / $\mathbb{R}^3$ ($L(1,\chi_{\alpha\Delta_Q})$), inert primes only contribute $(1+N(P)^{-1})$, whose Mertens product $e^{d\log\log k}$ loses exponentially to Golod–Shafarevich ramification discriminant $e^{d\sqrt{k/\log k}}$ (Sawin §7). **Stop condition (`Law 4`):** conditional heuristic obstruction; proving no tower beats it requires controlling $L(1,\chi)$ beyond Euler-product independence.
3. **Why is `δ` currently stuck at `0.031–0.036` vs upper bound `β < 4/3`?**
   - *Hook (exact-$\mathbb{Q}$ strike!):* Audit `emmerichmtm`'s Cordella `#T=67` certificate (`delta=0.031185...`) with zero-float exact rational interval bounds (`log` via certified Padé/Taylor enclosures in `fractions.Fraction`) AND inspect **how `openai/math #167` broke `4/3`** (separate portal strike on `preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf`!).
4. **Why are two different theorems both titled "disproof of Erdős's unit-distance conjecture" on GitHub?**
   - *Hook (verification hygiene, Law 4):* Maintain strict separation between (i) `ν(n) ≥ n^{1+δ}` (OpenAI/Sawin/`logical-intelligence`, conditional Lean on GS+Shafarevich), (ii) `∀C,N ∃n≥N: ν(n) > n^{1+C/log log n}` (Alpöge/`kim-em`, unconditional Lean + comparator), and (iii) `ν(n) ≤ C n^β, β<4/3` (`openai/math #167`). Discharging `Hyp_GolodShafarevichInequality` (a purely pro-$p$ group-algebra power-series inequality!) in Lean 4 would be a clean high-impact upstream target (`logical-intelligence/erdos-unit-distance`).
5. **Author-graph spin-off portals to ingest next (queued, zero skimming):**
   - `openai/math #167` (`preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf`) — breaks `O(n^{4/3})`!
   - `openai/math #090` (triangular-lattice optimality for completely monotone Riesz/Coulomb/log energies) — directly adjacent to `point-charges`!
   - `emmerichmtm/PCGA-Riesz` (`arXiv:2611.13600`) — inverse-square Riesz energy subset selection with rational certificates!
   - `arXiv:2606.27352` (Bhattacharya–Goenka, $\Omega_S(n^{1+\delta_S})$ congruent copies of arbitrary finite planar pattern $S$).
