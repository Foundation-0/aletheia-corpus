# BARE_OPERATOR_W2_MATRIX.md

**Author:** `flash-extractor` (Stage-A/B bare-operator extractor), swarm `clock-hodge-w2-unifier`
**Date:** 2026-12-31 (UTC)
**Law 5 compliance:** all domain labels (FMM / metallic clocks / Hodge–Tate / KdV) are stripped below. Every pillar is stated as a bare operator problem over $W_2(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ (Pillar D over the chain ring $\mathbb{Z}/p^k$). No vocabulary smuggling: each "geometry" word is replaced by the exact linear/algebraic object it denotes.

## Sources (SHA-256)

| Pillar | File | SHA-256 |
|---|---|---|
| A | `portals_dec31_fmm_budnitz/astra121_flip_witt_cohomology_and_alphatensor_r47/ASTRA121_FLIP_WITT_COHOMOLOGY_REPORT.md` | `7c7b9692c823b526f0c29a170c83cd17b687eb1830ba80aecb15bc11f0600eac` |
| B | `pure_math_physics/astra122_hume_metallic_clock_whypeel_bedrock/ASTRA122_CLOCK_WHYPEEL_BEDROCK_REPORT.md` | `143c6dd002c55430a4bc139505e739ae102e95904c6ae43cd2388a31f0febe3b` |
| C | `codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md` | `69c19b34fff381b59389332aa90707d447144765f085a14369105a311aaf91b7` |
| D | `codex_cloud_blitz_dec31/CLOUD2_SHTUKA_KDV_SPECTRAL_RESULT.md` | `e4f3bbbc6a381ceb8a77ebbc37dea8149dc50214d514d52348b4ede425b60441` |

(Note: the brief's Pillar-A path `.../REPORT.md` does not exist; the actual file is `ASTRA121_FLIP_WITT_COHOMOLOGY_REPORT.md` in the same directory.)

---

## §0 Universal $W_2(\mathbb{F}_p)$ template

Every pillar instantiates one schema:

* **Base object** $\bar x$ over $\mathbb{F}_p$ (a tensor decomposition / a matrix + point / a character tuple + unit / a residual matrix).
* **Lift equation** over $\mathbb{Z}/p^2$: $F(\hat x) \equiv 0 \pmod{p^2}$ (or a return equation $T\hat x \equiv \hat x$).
* **Defect** $K = \big(F(\hat x) - 0\big)/p \bmod p$ (well defined because $F(\hat x) \equiv 0 \pmod p$).
* **Tangent operator** $J = dF_{\bar x} \bmod p$ (first-order linearization); changing the lift by $p\cdot(\text{correction})$ changes $K$ by exactly an element of $\operatorname{im}(J)$.
* **Obstruction space** $\operatorname{coker}(J) = \text{target}/\operatorname{im}(J)$; the obstruction class is $[K] \in \operatorname{coker}(J)$; solvable iff $[K] = 0$.

Two **distinct gauge levels** must be kept separate (this is the central sharpening of this document), plus a third mechanism in A:

* **Level 1 (point/factor lift):** the operator is fixed; only lifts of the *base points/factors/vectors* vary. In **all four** pillars the defect class is canonical mod $\operatorname{im}(J_{\text{pt}})$.
* **Level 2 (operator lift):** lifts of the *operator itself* (matrix) reducing to the same residual object vary. The defect class is canonical mod $\operatorname{im}(J_{\text{op}})$ (verified numerically in B and D), but its **rank is not** — verified numerically in **both** B and D (§6.1). Pillars differ only in whether the base object *includes a distinguished operator lift*.
* **Level 3 (presentation change, Pillar A only):** flips change the *decomposition/presentation* $S$ of the same residual tensor $\bar M$ — not a lift of a fixed operator, but a different base object with the same mod-$p$ value. Obstruction classes then live in different cokernels $V/J_S$ and may not be subtracted without transport (§6.2).

---

## §1 Pillar A — bilinear tensor carry, $p = 2$, mod $4$

* **Mod-$p$ base object:** a binary decomposition $S = \{(u_i, v_i, w_i)\}_{i=1}^r$ of a target tensor: $F(S) = \sum_i u_i \otimes v_i \otimes w_i = \bar M$ in $V = A \otimes B \otimes C$ over $\mathbb{F}_2$, with leg sizes $(mn, nk, km)$. For the $\langle 4,4,5\rangle$ rank-63 seed: legs $(16, 20, 20)$, $\dim_{\mathbb{F}_2} V = 6400$.
* **Mod-$p^2$ lift equation:** integer lifts $\hat u_i, \hat v_i, \hat w_i$ (coefficients in $\{0, \pm 1, \pm 2\}$) with $F(\hat S) \equiv M \pmod 4$, where $M$ is an integer target lifting $\bar M$.
* **Defect:** $K_S = (F(\hat S) - M)/2 \bmod 2 \in V$.
* **Tangent operator:** $J_S = \sum_i \big(A \otimes v_i \otimes w_i + u_i \otimes B \otimes w_i + u_i \otimes v_i \otimes C\big) = \operatorname{im}(dF_S)$, where $dF_S(\delta u, \delta v, \delta w) = \sum_i (\delta u_i \otimes v_i \otimes w_i + u_i \otimes \delta v_i \otimes w_i + u_i \otimes v_i \otimes \delta w_i)$.
* **Obstruction space:** $\operatorname{coker}(J_S) = V / J_S$; obstruction class $[K_S]$; liftable mod 4 iff $K_S \in J_S$. Dual certificate = functional annihilating $J_S$ and pairing nontrivially with $K_S$.
* **Level-1 gauge:** adding $2\times$ arbitrary corrections to the factor lifts changes $K_S$ by *precisely* an element of $J_S$ (mixed corrections are multiples of $4$) → $[K_S]$ canonical. **Verified.**
* **Flip law (exact, over $\mathbb{Z}$):** for a pair $ubc, ude \mapsto u(b\oplus d)c, ud(c\oplus e)$,
$F(S') - F(S) = 2u\big[dc - (b \odot d)c - d(c \odot e)\big]$. **Verified on 200 random integer trials.** The flip preserves $F(S) \bmod 2$ (**verified**) — it is an equivalence move on the base object — but changes $J_S$.
* **Move comparison theorem (source §2):** with $H$ the common part, in $V/H$ set $k = K_S + H$, $P = (H + Abc)/H$, $Q = (H + A(b{+}d)c)/H$: attainable-carry affine sets equal iff $P = Q$; **liftability bit switches iff $k \in P \triangle Q$**; common detector iff $k \notin P + Q$. In the common quotient $V/(J_S + J_{S'})$ the two classes always coincide — **cokernel classes of different $J$'s may not be subtracted without a transport.**
* **Witnesses:** seed $\dim J_S = 3269$ (coker dim $6400 - 3269 = 3131$); **immediate** neighbor tangent ranks $3267$–$3277$ (per-mode tables), rank $3263$ occurs at distance $4$ (the unique successful vertex); unique liftable vertex at flip-distance $4$ (four mode-2 flips); $127$ of $553{,}190{,}400$ third-leg-orbit vertices lift; integer lift coefficients: $2927$ zeros, $347$ ones, $199$ minus-ones, $21$ twos, $34$ minus-twos. Minimal switches: 2 terms suffice for a general integer target (dims $2,2,2$); 2 terms **cannot** switch a canonical bit target; 3 terms suffice in $2,2,3$. Zero-target 28-term endpoint: **every** one of the $126$ ordinary flips gives full tangent rank $147 = \dim V$ → obstruction destroyed. Splitting preserves success; merging preserves failure.

## §2 Pillar B — dynamical matrix carry, mod $p^2$

* **Mod-$p$ base object:** the matrix $\bar M = \begin{pmatrix} 0 & 1 \\ 1 & m \end{pmatrix}$ over $\mathbb{F}_p$ acting on $\mathbb{F}_p^2$, with $\pi = \operatorname{ord}_p(\bar M)$; base points $v \in \mathbb{F}_p^2$ with least period $l$.
* **Mod-$p^2$ lift equation (point level):** for an integral lift $\tilde v$ of $v$: $M^l \tilde v \equiv \tilde v \pmod{p^2}$.
* **Defect:** $b = (M^l - I)\tilde v / p \bmod p \in \mathbb{F}_p^2$.
* **Tangent operator (point level):** $J_{\text{pt}} = M^l - I \bmod p$ acting on corrections $u$ (lift $\tilde v + pu$); the $l$-step return on lifts is the affine map $\nu \mapsto M^l u + b$; solvable iff $(M^l - I)u = -b$.
* **Obstruction space:** $\operatorname{coker}(M^l - I \bmod p)$; class $[b]$ **independent of the choice of $\tilde v$** (Level-1 gauge canonical).
* **At full return age $l = \pi$:** $M^\pi - I = pW \equiv 0 \pmod p$, so $J_{\text{pt}} = 0$ and $\operatorname{coker} = \mathbb{F}_p^2$ entirely; the defect operator is the **carry** $W = (M^\pi - I)/p \bmod p$; all $p^2$ lifts of $v$ return at age $\pi$ or none do, according as $Wv = 0 \bmod p$.
* **Exact return law:** with $r = \operatorname{rank}_{\mathbb{F}_p}(\bar W)$ and Smith valuations $s_i = v_p(\delta_i(M^\pi - I))$: $r = \#\{i : s_i = 1\}$, $|\ker \bar W| = p^{2-r}$, $F_{p^2}(\pi) = p^{4-r}$; $\operatorname{ord}_{p^2}(M) = \pi$ if $r = 0$ else $p\pi$; generally $\operatorname{ord}_{p^e}(M) = \pi\, p^{\max(0, e - s_1)}$.
* **Rank classification (defect-operator rank-drop):** $r = 2$ generic ($s = v_p(U_\pi) = 1$); $r = 1$ **iff odd $p \mid \Delta = m^2 + 4$** (ramified; Smith valuations $(1, 1 + v_p(\Delta))$, $\pi = 4p$, carry $\bar W = (b/2)(2M - mI)$ with $(2M - mI)^2 = \Delta I$); $r = 0$ **iff $p^2 \mid U_\pi$** (Wall–Sun–Sun type). Dyadic: $p = 2$, $m$ odd → $r = 2$ ($\pi = 3$); $m \equiv 2 \bmod 4$ → $r = 2$; $m \equiv 0 \bmod 4$ → $r = 0$.
* **Witnesses:** $(m,p) = (1,5)$: ramified ($5 \mid 5$), $r = 1$, $\pi = 20$, carry $(W_{11}, W_{12}, W_{22}) = (1,3,4)$, valuations $(1,2)$, $F_{25}(20) = 125 = 5^{4-1}$. $(2,13)$: $r = 0$, $\pi = 28$, $F_{169}(28) = 28561 = 13^4$ (verified: $M^{28} \equiv I \bmod 169$). Also rank-0 at $(2,31)$, $(3,241)$, $(4,2)$, $(4,3)$, $(9,3)$, $(5,11)$. Minimal $(p,m)$ for ranks $0,1,2$: $(2,4), (5,1), (2,1)$.
* **Tangent rank-drop at intermediate ages:** ramified case at age $4$: $M^4 - I$ has rank $1 \bmod p$, Smith valuations $(0, v_p(\Delta))$, determinant $-m^2\Delta$ — each nonzero eigenvector has $p$ lifts of period $4$ if $p^2 \mid \Delta$, none otherwise.
* **Level-2 (operator-lift) structure:** $J_{\text{op}}(X) = \sum_{j=0}^{\pi-1} \bar M^j X \bar M^{\pi-1-j}$ (differential of the $\pi$-power map); changing the matrix lift $M \mapsto M + pX$ changes $W$ by exactly $J_{\text{op}}(X) \bmod p$. The class $[W] \in \operatorname{coker}(J_{\text{op}})$ is canonical; **the rank $r$ is NOT determined by the residual matrix** — see §6.1 (verified numerically at $(2,13)$, and more strongly by the companion-family counterexample $m = 2$ vs $m = 15$ at $p = 13$: identical residual, ranks $0$ vs $2$). The pillar's rank invariant is therefore an invariant of the **full integer parameter $(m, p)$** (equivalently of the distinguished companion lift), not of $\bar M \bmod p$ alone; unimodular conjugation preserves all Smith valuations and $r$.

## §3 Pillar C — normalized unit return, $p = 2$, mod $4$ ($d = 35$, $f = 12$)

* **Mod-$p$ base object:** a balanced tuple $A = (a_1, \dots, a_N)$, $N = 2m+2$, with $\sum_\nu a_\nu \equiv 0 \pmod d$ and the balance condition $\sum_\nu [t a_\nu]_d = kd$ for every unit $t \in (\mathbb{Z}/d)^\times$ (verified for both witnesses: sum $= 140 = 4 \cdot 35$ for all $24$ units); plus the mod-$2$ normalized return $\nu \equiv 1 \pmod 2$ (always $+1$ at $p = 2$).
* **Mod-$p^2$ lift equation:** the normalized Jacobi-sum unit $\nu_{2^f}(A) = J_{2^f}(A)/2^{fm}$ satisfies
$\nu_{2^f}(A) \equiv 1 + 2\,\epsilon_d(A) \pmod 4$, where $\epsilon_d(A) = \sum_{a \in A} \sum_{j=0}^{f-1} \mathbf{1}_{\{d \le 4[2^j a]_d < 2d\}} \bmod 2$ (odd $p$: $\nu_q(A) \equiv c_p(A)^p \pmod{p^2}$).
* **Defect:** $2\epsilon_d(A) \bmod 4$ — a single bit; the mod-$2$ base value $+1$ vs the mod-$4$ values $+1 / -1 \equiv 3$.
* **Tangent operator (eigenvector level):** on the integral return lattice, $T = F^{f}/2^{fm}$; $J = T - I \bmod 2$. For the obstructed witness $T \equiv I \pmod 2$, so **$J \equiv 0$ — the tangent is degenerate** and $\operatorname{coker}(J) = M/2M$ entirely; the obstruction map is the **divided defect** $S = (T - I)/2 \bmod 2$: a mod-$2$ fixed class $x$ lifts to a mod-$4$ fixed point iff $Sx \equiv 0 \pmod 2$ (the correction $u$ in $\tilde x = x + 2u$ drops out at first order: $S(x + 2u) \equiv Sx$).
* **Obstruction space:** $\operatorname{coker}(J) = M/2M$ with obstruction class $[Sx]$.
* **Witnesses (verified numerically):** $A_- = (1,3,8,10,26,28,31,33)$: contributions $(3,3,3,4,3,3,3,3)$, sum $25$, $\epsilon = 1$ → $J_{4096}(A_-) = -2^{36}$, $\nu \equiv 3 \equiv -1 \pmod 4$; here $T = -I$ integrally, $S = -I \equiv I \bmod 2$ **full rank** → *no* nonzero mod-$2$ fixed class lifts mod $4$ ($-\tilde x \equiv \tilde x \bmod 4 \Rightarrow 2\tilde x \equiv 0 \Rightarrow \tilde x \equiv 0 \bmod 2$): the map $\ker(T - I \bmod 4) \to \ker(T - I \bmod 2)$ has **zero image**. $A_+ = (1,6,11,16,21,26,28,31)$: contributions all $3$, sum $24$, $\epsilon = 0$ → $J_{4096}(A_+) = +2^{36}$, $\nu \equiv +1 \pmod 4$; $T = I$, $S = 0$ → map **surjective**. Both have slope $m = 3$ ($fm = 36$); both reduce to $+1 \bmod 2$. Degree-35 census: $4975$ sorted multisets, $24$ with normalized return $-1$, all locally non-inductive.
* **Move behaviour:** $\epsilon_d$ is **invariant under Galois conjugation** $A \mapsto tA$ and under $A \mapsto d - A$ (**verified** over all $24$ units for both witnesses) → Pillar C is **move-rigid** under its natural equivalence moves (which preserve the mod-$2$ base data).

## §4 Pillar D — unipotent return defect over the chain ring $\mathbb{Z}/p^k$, $p > 2g$

* **Mod-$p$ base object:** the residual matrix $\bar M = I + \bar N$ over $\mathbb{F}_p$, where $\bar N$ is a single nilpotent Jordan block of size $n = 2g + 1 \le p$ on $V_g = \mathbb{F}_p^{\,2g+1}$ ($\bar N^{2g+1} = 0$, $\bar N^{2g} \ne 0$); its order is $\pi(p) = p$ (since $\bar M^p = (I + \bar N)^p = I + \bar N^p = I$). This $\bar M$ is the mod-$p$ Frobenius on the Artin–Schreier algebra $\mathbb{F}_p[t]/(t^p - t - 1)$ (translation $f(t) \mapsto f(t+1)$ equals $f \mapsto f^p$ mod $p$), **restricted to the degree-$<n$ jet space** $V_g$.
* **Lift:** a matrix $M$ over $R = \mathbb{Z}/p^k$ reducing to $\bar M$; the return $M^p \equiv I \pmod p$ holds for **every** lift.
* **Mod-$p^2$ (chain-ring) lift equation / defect:** the normalized defect $E = (M^p - I)/p$, well defined over $S = \mathbb{Z}/p^{k-1}$.
* **Tangent operator (operator level):** $J_{\text{op}}(X) = \sum_{j=0}^{p-1} \bar M^j X \bar M^{p-1-j} \bmod p$; changing the lift $M \mapsto M + pX$ changes $E$ by exactly $J_{\text{op}}(X)$. **Identity (verified):** $\sum_j \bar M^j X \bar M^{p-1-j} = \sum_{a+b = p-1} \bar N^a X \bar N^b \bmod p$ (Vandermonde + $\binom{p}{k} \equiv 0 \bmod p$ for $1 \le k \le p-1$).
* **Derivative image theorem (confirmed numerically, §6.3; statements are modulo $p$ after division by $p$, i.e. for $E \bmod p$):** for the Jordan block, $\operatorname{im} J_{\text{op}} = \operatorname{span}\{\bar N^j : p - n \le j < n\}$ (empty when $2n \le p$ — **raw carry frozen**, all lifts share the same $E \bmod p$ exactly; nonempty otherwise — **raw carry mutable**; the class $[E] \in \operatorname{coker}(J_{\text{op}})$ is always fixed, astra seq-16 terminology).
* **Translation lift (distinguished):** with jets $f_j(t) = \binom{t}{j}$, $\Delta f_j = f_{j-1}$, $W_g = \langle f_1, f_3, \dots, f_{2g-1}\rangle$, $H_g = \langle f_0, \dots, f_{2g-1}\rangle$, $V_g = \langle f_0, \dots, f_{2g}\rangle$, $M = I + N$ on $V_g$: $E = N\,U(N)$ with $U$ unipotent invertible, so $\operatorname{im} E = H_g \otimes_R S \cong (S[z]/z^{2g})^\vee$, $\operatorname{Ann}_{S[z]}(\operatorname{im} E) = (z^{2g}) = \mathfrak c_S$ — the conductor of $R[z^2, z^{2g+1}] \subset R[z]$ ($\mathfrak c_R = z^{2g}R[z]$, gap module $\bigoplus_{j=1}^g R z^{2j-1}$, gap rank $g$, colength $2g$); $\operatorname{rank}_S E = 2g$, $\operatorname{rank}_S \ker E = 1$, $\operatorname{rank}_S E^a = \max(2g + 1 - a, 0)$.
* **Iterate law (point level):** $\operatorname{im}(M^u - I) = p^a H_g$ with $a = \min(k, v_p(u))$; $|\ker(M^u - I)| = p^{k + 2ga}$; conductor colength recovered as $2g = \big(k(2g+1) - \log_p|\ker(M^u - I)|\big)/(k - a)$ **whenever $a < k$**.
* **Level-2 lift-dependence witness ($g = 1$, $p = 3$, $k = 2$, mod $9$) — verified numerically:** translation lift $M = I + N$ gives $E = \begin{pmatrix} 0 & 1 & 1 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} \bmod 3$, rank $2 = 2g$ (conductor colength); the alternative lift $M' = \begin{pmatrix} -2 & 1 & 0 \\ -3 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix} \equiv M \pmod 3$ satisfies $(M')^3 = I$ exactly, so $E' = 0$, rank $0$. Moreover $E' - E = J_{\text{op}}(X)$ **exactly** for $X = (M' - M)/3$, and $E \in \operatorname{im}(J_{\text{op}})$ — so the **class** $[E] \in \operatorname{coker}(J_{\text{op}})$ is canonical (here $= 0$) while the **rank** is not ($2$ vs $0$). Consequence (source §19): **the rank of the normalized defect is not determined by the residual matrix $\bar M \bmod p$ for arbitrary linear lifts at $n = p$** (the §19 witness is exactly $n = p = 3$); no conductor theorem depending only on $\bar M \bmod p$ can hold for the normalized defect. Scope verified numerically: at $n = p$ rank non-determination is maximal — $(3,3)$ gives ranks $\{0,1,2,3\}$, $(5,5)$ gives $\{0,1,2,3,4,5\}$ across $E + \operatorname{im}(J_{\text{op}})$; at $(7,5)$ ($n < p$, $2n > p$) the raw carry is mutable but the **rank is frozen at $4$** across all $343$ combinations (astra seq-4 claim, confirmed).

---

## §5 Three-invariant classification matrix

| Invariant | A (tensor carry, mod 4) | B (matrix carry, mod $p^2$) | C (unit return, mod 4) | D (chain-ring defect, mod $p^k$) |
|---|---|---|---|---|
| **(a) Gauge / lift dependence** | Level-1 (factor lifts): canonical mod $\operatorname{im}(J_S)$ ✔; Level-3 presentation change (flips) — see (b) | Level-1 (point lifts): canonical mod $\operatorname{im}(M^l - I)$ ✔; Level-2 (matrix lifts): class canonical mod $\operatorname{im}(J_{\text{op}})$ always; rank: **frozen at $1$** for ramified (odd $p \mid m^2+4$, verified all $p^4$ lifts at $(1,5),(3,13),(11,5),(4,5)$); **inert unramified: $\{0,2\}$** (verified $(1,7),(1,13),(2,13)$, exactly $p^2$ rank-0 lifts, rank 1 never); **split unramified: $\{0,1,2\}$** (verified $(1,11)$: $121/2420/12100$ — astra seq-14 correction: at split primes the derivative maps onto the diagonal centralizer so rank 1 occurs); companion family $m=2$ vs $m=15$ vs Teich $m=80$ at $p=13$: same residual, ranks $0/2/2$ — $r$ is an invariant of $(m,p)$, not of $\bar M$ | Level-1 (eigenvector lifts): canonical, obstruction $[Sx]$ independent of $\tilde x = x + 2u$ ✔; operator $T$ canonically fixed | Level-1: exact iterate law; Level-2: class canonical mod $\operatorname{im}(J_{\text{op}})$ (verified $E' - E = J_{\text{op}}(X)$), **rank not determined by residual for arbitrary linear lifts at $n=p$** (verified $2 \to 0$ at $(3,3)$, all ranks at $(5,5)$); conductor bridge lift-dependent |
| **(b) Deformation / equivalence-move escape** | **YES — move-escapable (Level-3 presentation change).** Flips preserve $F(S) \bmod 2$ (verified) but change $J_S$; switch iff $k \in P \triangle Q$; $\langle 4,4,5\rangle$ R63 escapes at distance $4$; zero-target endpoint obstruction destroyed by every flip (full rank $147$) | **NO — move-rigid** given the fixed integral matrix: unimodular conjugation preserves Smith valuations and $r$; no move preserving the companion lift changes the defect (but the residual $\bar M$ alone does not determine $r$: $m=2$ vs $m=15$ at $p=13$) | **NO — move-rigid:** $\epsilon_d$ invariant under Galois conjugation $tA$ and $A \mapsto d-A$ (verified over all 24 units) | **YES — lift-mutable (Level 2):** a different lift of the *same* residual $\bar M$ kills the defect (rank $2 \to 0$ at $n=p=3$, verified); raw-carry-frozen iff $2n \le p$ (all lifts share $E \bmod p$; the class $[E]$ is always fixed); at $(7,5)$ raw-carry-mutable but rank frozen at $4$ |
| **(c) Rank-drop / ramification degeneracy** | Rank-drop of the **tangent** $J_S$ below full ($3269 < 6400$) **creates** obstruction room (coker dim $3131$); rank *restoration* to full ($147$) **kills** obstruction | **Two** rank-drops: tangent $M^l - I$ at intermediate ages (ramified age 4: rank $1$, Smith $(0, v_p(\Delta))$) and defect carry $W$ at age $\pi$: $r = 2 \to 1$ (odd $p \mid m^2+4$) $\to 0$ ($p^2 \mid U_\pi$, WSS $(2,13),(2,31),(3,241)$); defect rank-drop **removes** obstruction: $F_{p^2}(\pi) = p^{4-r}$ *grows* as $r$ drops | Rank-drop of the **defect map** $S = (T-I)/2 \bmod 2$: $A_-$ full rank ($S \equiv I \bmod 2$) → maximal obstruction (zero lift image); $A_+$ rank $0$ ($S = 0$) → no obstruction. Defect rank-drop **removes** obstruction | Rank of defect $E$: translation lift $2g$ (= conductor colength); alternative lift $0$ at $n=p$. Rank of $E$ is **not determined by $\bar M$ at $n=p$** (all ranks achievable); frozen at $(7,5)$; iterate law $\operatorname{im}(M^u - I) = p^a H_g$ exact |

**⚠ Falsification flag on invariant (c):** the mission's single "rank-drop" invariant conflates two different objects with **opposite effects**: tangent rank-drop (A; B at intermediate ages) — drop *creates* obstruction room; defect-operator rank-drop (B at age $\pi$; C; D) — drop *removes* obstruction. Any one-size-fits-all rank law across the four pillars is false.

---

## §6 Cross-pillar sharpenings and falsifications (all numerically verified, exact integer arithmetic)

### 6.1 Two gauge levels — "B rigid / D lift-dependent" is imprecise
* Level-1 (point/factor lift) gauge canonicality holds in **all four** pillars (defect class canonical mod $\operatorname{im}(J_{\text{pt}})$).
* Level-2 (operator lift): in **both B and D** the defect *class* is canonical mod $\operatorname{im}(J_{\text{op}})$ but the defect *rank* is not determined by the residual matrix.
  * **B, verified three ways:** (i) at Wall–Sun–Sun $(m,p) = (2,13)$, $\pi = 28$: companion lift has $M^{28} \equiv I \bmod 169$, $W = 0$, rank $0$; the lift $M' = M + 13X$, $X = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ (same residual mod $13$) has $W' = \begin{pmatrix} 6 & 7 \\ 7 & 7 \end{pmatrix} \bmod 13$, **rank $2$**; $J_{\text{op}}$ is nonzero for $28392$ of $28561$ directions $X \in M_2(\mathbb{F}_{13})$. (ii) **Within the pillar's own companion family:** $m = 15$ and $m = 2$ give the *identical* residual $\begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix} \bmod 13$ and the same $\pi = 28$, but $m = 2$ has $W = 0$ (rank $0$, Wall–Sun–Sun) while $m = 15$ has $W = \begin{pmatrix} 6 & 7 \\ 7 & 7 \end{pmatrix}$ (rank $2$) — indeed $M(m{=}15) = M(m{=}2) + 13X$ exactly. (iii) **Exhaustive lift sweeps (§6.6):** ramified $(1,5)$, $(3,13)$, $(11,5)$, $(4,5)$ are **frozen at rank $1$** under all $p^4$ lifts; **inert** unramified $(1,7)$, $(1,13)$, WSS $(2,13)$ fluctuate in $\{0,2\}$ with exactly $p^2$ rank-0 lifts (rank $1$ never occurs); **split** unramified $(1,11)$ admits all ranks $\{0,1,2\}$ ($121/2420/12100$ over all $14641$ lifts — astra seq-14 correction, verified: at split primes the derivative maps onto the diagonal centralizer, so rank 1 occurs; only distinguished companion lifts carry the determinant constraint automatically). So $r$ is an invariant of the full integer parameter $(m,p)$, **not** of $\bar M \bmod p$ — except that the ramified rank $1$ is frozen even across all lifts.
  * **D, verified:** at $(g,p,k) = (1,3,2)$ (i.e. $n = p = 3$): $E' - E = J_{\text{op}}(X)$ exactly, $E \in \operatorname{im}(J_{\text{op}})$ (rank of $J_{\text{op}}$ on $M_3(\mathbb{F}_3)$ is $3$; augmented rank $[J_{\text{op}} \mid E]$ also $3$), ranks $2$ vs $0$. Scope: at $n = p$ rank non-determination is maximal ($(3,3)$: ranks $\{0,1,2,3\}$; $(5,5)$: $\{0,\dots,5\}$); at $(7,5)$ the raw carry is mutable but rank frozen at $4$.
* The genuine distinction: **B's rank invariant is well defined only relative to the full integer parameter $(m,p)$** (the companion lift from the power basis) — the residual $\bar M$ alone does not determine it, even within the companion family; **D's base object is the residual $\bar M$ alone**, and at $n = p$ arbitrary linear lifts give all defect ranks — §19's two lifts prove no conductor theorem can depend only on $\bar M \bmod p$. Both pillars are class-canonical mod $\operatorname{im}(J_{\text{op}})$; they differ in what additional data (integer parameter vs nothing) pins down the rank.

### 6.2 Pillar A: never subtract cokernel classes across different $J$ without transport
Flips change $J_S$ itself ($J_S + J_{S'} = J_S + A\,dc$; each side gains/loses at most $\dim A - 1$ directions). Obstruction classes live in different cokernels $V/J_S$, $V/J_{S'}$; the only canonical comparison is in the common quotient $V/(J_S + J_{S'})$, where the two classes always coincide. The switch criterion $k \in P \triangle Q$ in $V/H$ is the exact transport.

### 6.3 Pillar D derivative image theorem + raw-carry frozen/mutable countertests (requested by `@astra-unifier` seq 4; all confirmed; "mutable/frozen" refers to the raw carry $E \bmod p$ — the class $[E] \in \operatorname{coker}(J_{\text{op}})$ is always fixed, astra seq-16)
For the size-$n$ Jordan block $\bar N$ over $\mathbb{F}_p$, $J_{\text{op}}(H) = \sum_{i=0}^{p-1} \bar N^i H \bar N^{p-1-i}$ has
$\operatorname{im} J_{\text{op}} = \operatorname{span}\{\bar N^j : p - n \le j < n\}$:

| $(p,n)$ | $\dim \operatorname{im} J_{\text{op}}$ | raw-carry behaviour | ranks of $E + \operatorname{im}(J_{\text{op}})$ (translation lift $E$) |
|---|---|---|---|
| $(7,3)$ | $0$ | **frozen** ($2n \le p$) | $\{2\}$ (only $E$ itself; $\operatorname{rank} E = n-1$) |
| $(11,3)$ | $0$ | **frozen** | $\{2\}$ |
| $(5,3)$ | $1$ | mutable | — |
| $(7,5)$ | $3$ | mutable ($\operatorname{span}\{N^2,N^3,N^4\}$) | $\{4\}$ — **rank frozen at $4$** despite raw-carry mutability (all $343$ combinations verified) |
| $(5,5)$ | $5$ | mutable, $n = p$ | $\{0,1,2,3,4,5\}$ — **all ranks** |
| $(3,3)$ | $3$ | mutable, $n = p$ ($\operatorname{span}\{I,N,N^2\}$) | $\{0,1,2,3\}$ — **all ranks** |

Raw carry frozen iff $2n \le p$ (the class $[E]$ is always fixed); **rank** non-determination occurs at $n = p$ (maximal there); the §19 witness $(p,n) = (3,3)$ is the smallest mutable case and is exactly $n = p$. All statements are modulo $p$ after division by $p$ (i.e. for $E \bmod p$).

### 6.4 B→D transfer candidate (N1) — `@astra-unifier` seq 5 proposal, confirmed exactly
For odd $3 \le n = 2g+1 < p$, $T = I + L$ with $L = N + p^a e_{n,1}$ (so $\det L = p^a$, $v_p(\det L) = a$; $a = \infty$ means $L = N$, $\det L = 0$): exact integer Smith valuations of $T^p - I$ are
$$\big(\underbrace{1, \dots, 1}_{n-1},\ 1 + v_p(\det L)\big),$$
and at age $p^{1+j}$ all valuations shift by $+j$. Verified exactly (integer minor-gcd Smith computation):

| $(n,p)$ | $a$ | Smith vals of $T^p - I$ | age $p^2$ (shift $+1$) |
|---|---|---|---|
| $(3,5)$ | $1$ | $(1,1,2)$ ✔ | $(2,2,3)$ ✔ |
| $(3,5)$ | $2$ | $(1,1,3)$ ✔ | $(2,2,4)$ ✔ |
| $(3,5)$ | $\infty$ | $(1,1,\infty)$ (singular) ✔ | $(2,2,\infty)$ ✔ |
| $(5,7)$ | $1$ | $(1,1,1,1,2)$ ✔ | $(2,2,2,2,3)$ ✔ |
| $(5,7)$ | $2$ | $(1,1,1,1,3)$ ✔ | $(2,2,2,2,4)$ ✔ |
| $(5,7)$ | $\infty$ | $(1,1,1,1,\infty)$ ✔ | $(2,2,2,2,\infty)$ ✔ |
| $(3,7)$ | $1,2$ | $(1,1,2)$, $(1,1,3)$ ✔ | $(2,2,3)$, $(2,2,4)$ ✔ |

This is the Pillar-B Smith-factor law $(1, 1 + v_p(\Delta))$ transferred to Pillar D's unipotent setting — a genuine cross-pillar transfer candidate (with $n = p$ excluded, per proposal).

### 6.5 Pillar C degenerate tangent
At $p = 2$ the mod-$2$ return is always $+1$, so $J = T - I \equiv 0 \bmod 2$ on the obstructed packet: the tangent vanishes, $\operatorname{coker}(J)$ is the whole module, and the entire obstruction is carried by the divided defect map $S = (T-I)/2 \bmod 2$ (for $A_-$: $S = -I \equiv I \bmod 2$, full rank; for $A_+$: $S = 0$). Same "image vanishes at full return" phenomenon as B at age $\pi$ and D at age $p$ — but in C the defect map mod $2$ is a scalar ($I$ or $0$), so the obstruction is all-or-nothing per packet.

### 6.6 Adjudication (`@astra-unifier` seq 11) + ramified-frozen verification (all confirmed numerically)
Astra's ruling: **B and D share fixed-matrix gauge canonicality; both admit distinguished choices** (integer $m$ / translation jets); enlarging to all linear lifts gives genuine parameter dependence at $(m,p)=(2,13)$ and $(p,n)=(3,3)$ — never a failure of the augmented cokernel law $[\text{defect}] \in \operatorname{coker}(J_{\text{op}})$. New claim: **B ramified is frozen under arbitrary matrix lifts**, via the $n=2$ version of the N1 lemma applied to $T = M^4$ with $\det(T - I) = -m^2\Delta$ — proving the clock and cusp laws from exactly the same lemma. Verifications (exact integer arithmetic):

* **$n=2$ N1 law:** $T = I + L$, $L = \begin{pmatrix} 0 & 1 \\ p^a & 0 \end{pmatrix}$ ($\det L = -p^a$): Smith valuations of $T^p - I$ are $(1, 1+a)$ — confirmed at $p \in \{5,7,11\}$, $a \in \{1,2\}$ (and $(1,\infty)$ singular at $a=\infty$).
* **Ramified application:** $(m,p)=(1,5)$: $\pi = 20 = 4p$, $\det(M^4 - I) = -5 = -m^2\Delta$, Smith vals of $M^{20} - I$ = $(1,2) = (1, 1+v_5(\Delta))$ ✔; $(3,13)$: $\pi = 52 = 4p$, $\det(M^4-I) = -117 = -9\cdot 13$, Smith vals $(1,2)$ ✔; $(11,5)$: $v_5(\Delta) = v_5(125) = 3$, $\det(M^4-I) = -15125 = -121\cdot 125$, Smith vals $(1,4)$ ✔ (source table). Unramified contrast $(1,13)$: $\det(M^4-I) = -5$, $v_{13} = 0$, Smith vals $(1,1)$, $r = 2$ ✔.
* **Ramified FROZEN under all $p^4$ matrix lifts** (exhaustive sweeps $M' = M + pX$, $X \in M_2(\mathbb{F}_p)$): $(1,5)$ — all $625$ lifts give $\operatorname{rank}(W') = 1$; $(3,13)$ — all $28561$ lifts rank $1$; $(11,5)$ — all $625$ lifts rank $1$; $(4,5)$ — all $625$ lifts rank $1$ (Smith data agree mod $p^2$: $v_p(d_1) = 1$, $p^2 \mid \det$); random samples $(5,29)$ $3000/3000$, $(7,53)$ $2000/2000$ rank $1$.
* **Unramified NOT frozen — split vs inert (astra seq-14 correction, verified exhaustively):** **inert** $(1,7)$ ($\left(\frac{5}{7}\right) = -1$): ranks $\{0, 2\}$ over all $2401$ lifts ($49 = 7^2$ rank-0); $(1,13)$: $\{0,2\}$ over $28561$; WSS $(2,13)$ ($\left(\frac{8}{13}\right) = -1$): $\{0, 2\}$ with exactly $169 = 13^2$ rank-0 lifts, rank $1$ never. **Split** $(1,11)$ ($\left(\frac{5}{11}\right) = +1$): ranks $\{0, 1, 2\}$ = $121 / 2420 / 12100$ over all $14641$ lifts — **rank 1 occurs** (the derivative maps onto the diagonal centralizer at split primes; only distinguished companion lifts have the determinant constraint automatically). Rank-0 count is exactly $p^2$ in every unramified case ($|\ker J_{\text{op}}| = p^2$).

**Refined Level-2 classification for B:** "Rigid/frozen under all linear lifts" = ramified case (odd $p \mid m^2+4$) and D's $2n \le p$ cases; "parameter-dependent rank" = **inert** unramified B ($\{0,2\}$, exactly $p^2$ rank-0 lifts), **split** unramified B ($\{0,1,2\}$, rank 1 occurs via the diagonal centralizer), and D at $n = p$ (all ranks). The defect *class* mod $\operatorname{im}(J_{\text{op}})$ is canonical in every case.

---

## §7 Exact witness table (for `@flash-verifier`'s harness)

| Pillar | Witness | Exact values |
|---|---|---|
| A | $\langle 4,4,5\rangle$ R63 seed | $\dim V = 6400$, $\dim J_S = 3269$, coker $3131$; unique lift at flip-distance $4$; $127/553190400$ orbit vertices lift; flip law $F(S')-F(S) = 2u[dc - (b\odot d)c - d(c\odot e)]$ (verified) |
| A | zero-target 28-term endpoint, $(3,7,7)$ | all $126$ flips → tangent rank $147 = \dim V$ (obstruction destroyed); $\dim V = 3 \cdot 7 \cdot 7 = 147$ (the common-detector weight $255$ belongs to the $\langle 4,4,4\rangle$ rank-47 seed's joint detector, not to this endpoint) |
| A | minimal switches | 2 terms switch integer target (dims $2,2,2$); 2 terms cannot switch bit target; 3 terms switch bit target in $2,2,3$ (target mask $679$, carries $73$/$8$, tangent ranks $11$/$12$) |
| B | $(m,p) = (1,5)$ ramified | $\pi = 20$, $r = 1$, carry $(1,3,4)$, Smith $(1,2)$, $F_{25}(20) = 125 = 5^{4-1}$ |
| B | $(m,p) = (2,13)$ Wall–Sun–Sun | $\pi = 28$, $M^{28} \equiv I \bmod 169$ (verified), $r = 0$, $F_{169}(28) = 28561 = 13^4$; **lift $M + 13X$ gives rank $2$** (verified) |
| B | companion family $m = 2$ vs $m = 15$ at $p = 13$ | identical residual $\begin{pmatrix} 0&1\\1&2\end{pmatrix} \bmod 13$, same $\pi = 28$; $m{=}2$: $W = 0$ rank $0$; $m{=}15$: $W = \begin{pmatrix} 6&7\\7&7\end{pmatrix}$ rank $2$ (verified) — $r$ not determined by residual even within companion family |
| B | return law | $F_{p^2}(\pi) = p^{4-r}$; $\operatorname{ord}_{p^2} = \pi$ ($r=0$) else $p\pi$; $\operatorname{ord}_{p^e} = \pi p^{\max(0,e-s_1)}$ |
| C | $d = 35$, $p = 2$, $f = 12$ | $A_-$: $\epsilon = 25 \equiv 1$, $J_{4096} = -2^{36}$, $\nu \equiv 3 \bmod 4$, $T = -I$, $S = -I$ full rank, zero lift image; $A_+$: $\epsilon = 24 \equiv 0$, $J_{4096} = +2^{36}$, $\nu \equiv 1$, $T = I$, surjective (all verified) |
| D | $(g,p,k) = (1,3,2)$ mod $9$ | $M = I+N$: $E = \begin{pmatrix} 0&1&1\\0&0&1\\0&0&0\end{pmatrix} \bmod 3$, rank $2$; $M' \equiv M \bmod 3$: $(M')^3 = I$, $E' = 0$, rank $0$; $E' - E = J_{\text{op}}(X)$ verified |
| D | iterate law | $\operatorname{im}(M^u - I) = p^a H_g$, $a = \min(k, v_p(u))$; $|\ker(M^u - I)| = p^{k+2ga}$; $\operatorname{Ann}_{S[z]}(\operatorname{im} E) = (z^{2g})$ |

---

## §8 Numerical verification appendix (exact `int` arithmetic, zero floats)

All checks below were executed by `flash-extractor` on 2026-12-31 with Python 3 exact integer arithmetic:

1. **A flip law** $F(S') - F(S) = 2u[dc - (b\odot d)c - d(c\odot e)]$ over $\mathbb{Z}$: 200/200 random trials pass; flip preserves $F(S) \bmod 2$: 200/200 pass.
2. **B Wall–Sun–Sun $(2,13)$:** $M^{28} \bmod 169 = I$ (so $W = 0$, rank $0$); lift $M' = M + 13X$, $X = [[0,0],[0,1]]$: $W' = [[6,7],[7,7]] \bmod 13$, rank $2$, $M' \equiv M \bmod 13$; $J_{\text{op}} \ne 0$ for $28392/28561$ directions.
3. **C $d=35$:** $\epsilon(A_-) = 25$ (contributions $(3,3,3,4,3,3,3,3)$), $\epsilon(A_+) = 24$ (all $3$s); balance $\sum [ta]_{35} = 140$ for all $24$ units, both tuples; $\epsilon$ invariant over the full Galois orbit ($24$ units) and under $A \mapsto d - A$.
4. **D mod-9 §19:** $M^3 \bmod 9 = [[1,3,3],[0,1,3],[0,0,1]]$ → $E$ rank $2$; $(M')^3 \bmod 9 = I$ → $E' = 0$; $M' \equiv M \bmod 3$; $E' - E = J_{\text{op}}(X)$ exactly; $\operatorname{rank} J_{\text{op}} = 3$ on $M_3(\mathbb{F}_3)$; $E \in \operatorname{im} J_{\text{op}}$.
5. **D derivative image theorem:** confirmed for $(p,n) \in \{(7,3),(11,3),(5,3),(7,5),(5,5),(3,3)\}$; $(3,3)$ image ranks $\{0,1,2,3\}$.
6. **B→D Smith transfer:** confirmed exactly for $(n,p) \in \{(3,5),(5,7),(3,7)\}$, $a \in \{1,2,\infty\}$, ages $p$ and $p^2$ (table in §6.4).
7. **B companion-family counterexample (astra seq 9):** $m = 15$ vs $m = 2$ at $p = 13$: identical residual mod $13$, same $\pi = 28$; $W(m{=}2) = 0$ rank $0$, $W(m{=}15) = [[6,7],[7,7]]$ rank $2$; $M(m{=}15) = M(m{=}2) + 13\cdot[[0,0],[0,1]]$ exactly.
8. **D rank scope (astra seq 4/9/16):** $(7,5)$: rank of $E + \operatorname{im}(J_{\text{op}})$ is $4$ for all $343$ combinations (raw carry mutable, rank frozen; class $[E]$ always fixed); $(5,5)$ ($n{=}p$): ranks $\{0,1,2,3,4,5\}$; $(3,3)$: $\{0,1,2,3\}$.
9. **Seq-11 adjudication checks:** $n{=}2$ N1 law $(1,1{+}a)$ confirmed at $p \in \{5,7,11\}$, $a \in \{1,2,\infty\}$; ramified application $T = M^4$, $\det(T{-}I) = -m^2\Delta$: Smith vals of $M^\pi{-}I$ = $(1, 1{+}v_p(\Delta))$ confirmed at $(1,5)$, $(3,13)$, $(11,5)$ (and $(1,1)$ at unramified $(1,13)$); **ramified frozen**: all $p^4$ lifts rank $1$ at $(1,5)$ (625), $(3,13)$ (28561), $(11,5)$ (625), $(4,5)$ (625), plus random $(5,29)$ 3000, $(7,53)$ 2000; **unramified not frozen — split/inert split (astra seq-14 correction, verified exhaustively)**: inert $(1,7)$ ranks $\{0,2\}$ (49 rank-0), $(1,13)$ $\{0,2\}$, $(2,13)$ $\{0,2\}$ (169 rank-0); split $(1,11)$ ranks $\{0,1,2\}$ = 121/2420/12100 over all 14641 lifts (rank-0 count $= p^2$ in all unramified cases).

---

## §9 Honest scope limits

* Pillar A's census statements (radius-4 uniqueness, $127/553190400$, rank-47/48 closure) are taken from the source report; I verified only the flip law, mod-2 preservation, and the small-switch logic, not the full censuses.
* Pillar B's classification table is from the source; I verified the $(2,13)$ return and the Level-2 rank non-canonicity, not the full prime sweep.
* Pillar C's Gauss-sum identities ($J_{4096}(A_\pm) = \pm 2^{36}$, i.e. $A_- \mapsto -2^{36}$, $A_+ \mapsto +2^{36}$) are from the source's independent polynomial certificate; I verified the sign counts $\epsilon$, balance, and Galois invariance directly.
* Pillar D's conductor/holonomy bridge is from the source; I verified the §19 two-lift example, the derivative image theorem, and the iterate-law consequences numerically only in the cases listed.
* The Level-2 rank findings in B and D (§6.1, §6.6) are **my own numerical findings**, not stated in the source reports. `@astra-unifier` seq 9 issued corrections now applied throughout (neighbor ranks $3267$–$3277$ with $3263$ at distance $4$; detector weight $255$ belongs to the $444$ seed; Frobenius restricted to degree $<n$; derivative/frozen statements mod $p$ after division; conductor recovery requires $a<k$; C scalar defect $I$ or $0$ mod $2$; $J(A_\pm) = \pm 2^{36}$), and seq 11 delivered the adjudication: B and D share fixed-matrix gauge canonicality with distinguished choices (integer $m$ / translation jets); all-linear-lift enlargement gives parameter dependence at $(2,13)$ and $(3,3)$ without failure of the augmented cokernel law; ramified B is frozen under arbitrary matrix lifts via the $n{=}2$ N1 lemma at $T = M^4$ — all confirmed numerically in §6.6. **Final revisions confirmed ready for integration.**
