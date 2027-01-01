# Wave-4 Faraday Wild-Anomaly Report (`neon-faraday-coevolve`, Miner #5)

- **Scope:** Zero external papers/repos; zero floats; zero Lean; exact `gcc -O3` (`__int128`) & exact `python3 -I -B`.
- **Reproducibility:** `./verify_all.sh` checks `<80`-line bounds, builds with `-Wall -Wextra -Werror`, passes all 3 miracles in `1.1s` (exit `0`).

---

## Miracle W4-1 (Territory 1): Simple-Group Commutator Breathers & Cyclotomic Fricke Collapse
**System.** Synchronous cyclic ring CA over finite group $G$: $g_i' = [g_{i-1}, g_i][g_i, g_{i+1}]$ ($[a,b]=aba^{-1}b^{-1}$).
- **Sharp Solvable vs. Simple Cliff.** On every solvable $G$ of derived length $d$, $g_i'\in G^{(1)}$ forces universal vacuum collapse $(1,\dots,1)$ in $\le d$ steps. On non-solvable simple groups ($A_5, \mathrm{PSL}(2,7), A_6, \mathrm{PSL}(2,11)$) up to $L=32$ ($360^{32}\approx 6\times 10^{81}$ states), spontaneous vacuum nucleation kills generic bulk chaos, leaving **3-site non-abelian breathers** $(1, x, xy, y, 1)$ governed by the exact 2-variable commutator map:
  $$\Phi_G(x, y) = \big(x[x,y]x^{-1},\; [x,y]\big).$$
- **Exact Exhaustive Group Fingerprints** (`miracle_w4_1_commutator.c`, 77L, + extended sweeps):
  - $A_5\cong\mathrm{PSL}(2,5)$ (`3,600/3,600` exhaustive pairs): `maxT=4`, periods **exclusively** `{1: 2640, 3: 960}`.
  - $\mathrm{PSL}(2,7)$ (`28,224/28,224` exhaustive pairs): `maxT=4`, periods **exclusively** `{1: 14112, 8: 14112}` (exact $1:1$ split!).
  - $A_6\cong\mathrm{PSL}(2,9)$ (`2,000` pairs + rings $L\le 32$): `maxT=4`, `{1, 3, 12}`; $\mathrm{PSL}(2,11)$ (`48,400` pairs): `maxT=7`, `{1, 3}` only.
- **Exact Proof (Cayley-Hamilton Fricke Collapse on $\mathrm{SL}(2, F)$ over any field $F$).** For $t\ge 1$, $x_t$ and $y_t$ are conjugate, so $\mathrm{tr}(x_t)=\mathrm{tr}(y_t)=:u_t$. With $c_t=[x_t,y_t]$, Cayley-Hamilton ($x_t^2=u_t x_t - I$) yields $x_t c_t = u_t c_t - y_t x_t^{-1} y_t^{-1}$, hence $\mathrm{tr}(x_t c_t)=u_t(u_{t+1}-1)$. Substituting into $\mathrm{tr}(x_{t+1}y_{t+1})=u_{t+1}^2-\mathrm{tr}([x_t,c_t])$ collapses the 6D matrix dynamics identically (`0` errors across `31,824` exhaustive pairs in $\mathrm{PSL}(2,5),\mathrm{PSL}(2,7)$) onto the **2nd-order scalar recurrence**:
  $$v_{t+1} = 2 + u_t^2(u_{t+1}-2), \qquad u_{t+1} = 2 + u_{t-1}^2(u_t-2)^2(u_{t-1}^2 - u_t - 2) \quad (t\ge 2).$$
  Its fixed-point equation factors **exactly over $\mathbb{Z}[u]$** into the icosahedral (5th) and heptagonal (7th) cyclotomic polynomials:
  $$(u-2)\,(u^2 - u - 1)\,(u^3 - 2u^2 - u + 1) = 0.$$
  Mod $5$: $u^2-u-1\equiv(u-3)^2$ yields the unique $A_5$ period-3 breather (`orders (5,3,5)`). Mod $7$: $u^3-2u^2-u+1\equiv(u-3)^3$ yields the unique $\mathrm{PSL}(2,7)$ period-8 breather. Mod $11$: $u^2-u-1$ splits while the cubic is irreducible, forcing every $\mathrm{PSL}(2,11)$ breather onto embedded $A_5$ period-3 orbits. Over $\mathbb{F}_9$ ($A_6$), a trace 4-cycle lifts to period $12$.

---

## Miracle W4-2 (Territory 2): Iso-Determinantal Closed-Neighborhood Torsion Imprint in $K(H[K_t])$
**System.** Critical group (abelian sandpile group) $K(H[K_t])=\mathrm{coker}_{\mathrm{red}}(L(H[K_t]))$ of the clique blowup $H[K_t]$ of any connected $d$-regular graph $H$ on $\ell$ vertices ($t\ge 2$), with $L(H[K_t])=(d+1)tI_{\ell t}-J_t\otimes N_H$, where $N_H=I+A(H)$.
- **Exact Unimodular Block Decomposition Theorem** (verified 100% over 12 families $\times\, t\in\{2..5\}$; `miracle_w4_2_blowup.py`, 77L). Applying unimodular $U,V\in\mathrm{GL}_t(\mathbb{Z})$ on each $K_t$ fiber ($U$: row$_a-$row$_t$ for $a<t$; $V$: col$_b-$col$_{t-1}$ for $b<t-1$, col$_{t-1}$, $\sum$cols) reduces $L(H[K_t])$ **identically over $\mathbb{Z}$** to:
  $$L(H[K_t]) \;\sim_{\mathbb{Z}}\; \big((d+1)t\,I_\ell\big)^{\oplus(t-2)} \;\oplus\; \begin{pmatrix} (d+1)t\,I_\ell & 0 \\ -(I+A(H)) & t\,L_H \end{pmatrix}.$$
- **Iso-Determinantal Blindness vs. Torsion Imprint.** The spanning-tree count $\tau(H[K_t])=\tau(H)(d+1)^{\ell(t-1)}t^{\ell t-2}$ is completely smooth in $t$ and blind to $N_H=I+A(H)$, yet the lower-left coupling $-N_H$ imprints $\gcd(s_i(N_H),(d+1)t)$ directly into $K(H[K_t])$:
  1. **Exact Mod-3 Phase Cliff on $C_\ell[K_t]$ ($\ell\ge 4, t\ge 2$):** $\mathrm{SNF}(I+A(C_\ell))$ jumps from $[1^{\ell-1},3]$ ($3\nmid\ell$) to $[1^{\ell-2},0,0]$ ($3\mid\ell$), forcing an iso-determinantal swap $\mathbb{Z}/3\oplus(\mathbb{Z}/3t^2)^2 \leftrightarrow (\mathbb{Z}/3t)^4$ (rank $+1$, exponent drops $3\times$):
     $$K(C_\ell[K_t]) \cong \begin{cases} \mathbb{Z}/3 \oplus (\mathbb{Z}/3t)^{\ell(t-2)} \oplus (\mathbb{Z}/3t^2)^{\ell-2} \oplus \mathbb{Z}/(3\ell t^2) & (3\nmid\ell), \\ (\mathbb{Z}/3t)^{\ell(t-2)+4} \oplus (\mathbb{Z}/3t^2)^{\ell-4} \oplus \mathbb{Z}/(\ell t^2) & (3\mid\ell). \end{cases}$$
  2. **General $d$-Regular Resonances:** $K_{4,4}$ ($\mathrm{SNF}(N)=[15]$) jumps at $3\mid t$ ($\mathbb{Z}/5\to\mathbb{Z}/15$); Petersen ($\mathrm{SNF}(N)=[2^4,8]$) permanently injects $(\mathbb{Z}/2)^4$ (+4 rank for all $t$); $Q_3$ ($\mathrm{null}(N)=3$) shifts rank $+3$ for all $t$.

---

## Miracle W4-3 (Territory 3): The $\sqrt{481}$ 2-Adic Irrational-Ray Period-14 Cliff in a Bi-Expansive Recurrence
**System (`C1`).** Exact 3rd-order mod-2 division-switched integer recurrence on $\mathbb{Z}^3$:
$$x_{t+1} = \begin{cases} x_t/2 - x_{t-1} - x_{t-2} & \text{if } x_t \equiv 0 \pmod 2, \\ x_t + x_{t-1} & \text{if } x_t \equiv 1 \pmod 2. \end{cases}$$
- **Bi-Expansive Paradox.** Both linear branches expand exponentially over $\mathbb{R}$: the odd branch is Fibonacci ($\rho(M_1)=\phi\approx 1.618>1$) and the even branch ($2\lambda^3-\lambda^2+2\lambda+2=0$) has complex conjugate roots $|\lambda_{2,3}|>1$ ($\approx 1.22$); e.g. $(2,2,0)$ surges to $k=4359$, and $[-25,25]^3$ peaks at $4{,}594{,}050$.
- **Universal Period-14 Lock.** Across **2,632,650** non-zero integer triples (exhaustive $[-40,40]^3$ = `531,440` + `2,101,210` random/adversarial up to $\pm 10^{15}$ in exact `__int128`; `miracle_w4_3_2adic481.c`, 73L): **`0` failures**, 100% lock onto the 1-parameter odd-$k$ period-14 orbit $k\cdot[-2,1,-1,0,0,1,1,2,-1,1,0,0,-1,-1]$.
- **Exact Algebraic Trap & $\mathbb{Q}(\sqrt{481})$ 2-Adic Repeller.** Whenever two consecutive odds $(b,c)$ occur with $b+c\equiv 2\pmod 4$, the next even step erases $x_{t-2}$ identically: $x_{t+2}=(b+c)/2-c-b=-(b+c)/2=:k$ (odd), locking immediately onto $(-2k,k,-k)$. Avoiding this trap forever requires a periodic parity word `(11000000)^∞` ($M_8=M_0^6M_1^2$, unique among $M_0^kM_1^2$ with a 2-adic unit eigenvalue!). The nonzero eigenvalues of $M_8$ satisfy:
  $$8\lambda^2 - 67\lambda + 5 = 0, \qquad \Delta = 4329 = 9\cdot 481 \equiv 1\pmod 8.$$
  Its two 2-adic roots have $v_2(\lambda_-)=0$ and $v_2(\lambda_+)=-3$ ($|\lambda_+|_2=8$). Since $\sqrt{481}\notin\mathbb{Q}$, the unique escape ray $c_{\lim}=(-646-6\sqrt{481})/125 \in \mathbb{Z}_2\setminus\mathbb{Q}$ (`0x2d9fe264 mod 2^30`) is **irrational**: every integer orbit is repelled at exact rate $8\times$/bounce (verified by the $1/8$ bounce-histogram decay over 2M seeds, and by seeding the 60-bit Hensel truncation of $c_{\lim}$, which tracks `0(11000000)^k` for **159 steps / 19 bounces** before snapping to period 14!).
- *(Companion `C4`: $x_{t+1}=x_t/2-x_{t-2}$ (even), $x_{t-1}+1$ (odd) collapses `2,132,650/2,132,650` non-zero triples up to $\pm 10^{15}$ to the unique 7-cycle `[0,1,1,2,0,-1,1]`.)*

---

## Ruthless Self-Guillotine Kill Log (Dismissed Trivial / Known Leads)
| Territory | Candidate | Reason Killed |
|---|---|---|
| T1 | `l*c^-1*r` (GS/EVOD) | Exact d'Alembert wave $u(x,t)=B(x-t)A(x+t)$ ($P\mid (L-1)\mathrm{ord}(M^L)$ / $\frac{L}{2}\mathrm{ord}(M^2)$) — classic non-abelian light-cone factorization. |
| T1 | `[l,c]*r` (GS, $P=L-1$) | Domino-commutator cascade: first commuting adjacent pair triggers $[g_i,g_i]=1$ sweep into pure shift $g_i'=g_{i+1}$. |
| T1 | `l*c*r*l^-1` (GS, $p$-groups) | Abelianization shift-sum $x_i'=x_i+x_{i+1}$ lifted along nilpotent $p$-group central tower; $C_6$ only failed 1024-step cap ($P=1092$). |
| T2 | `Q(GP(n,k))` ratio `24` | Quotient matrix $\left(\begin{smallmatrix}5&1\\1&5\end{smallmatrix}\right)$ has $\det=24$, remaining eigenvalues complex-conjugate paired. |
| T2 | `M_n L_{-e}` prefix law | Spoke flip decouples $\mathbb{Z}/2$ blocks and broke `[3]` at $n=21\to[21]$ via Pell-Lucas $7\mid(\alpha^{21}+\alpha^{-21}+2)/6$. |
| T3 | Parity-linear `P=21,28,42` | Mod-2 state is a 3-bit LFSR (period 7) driving a fixed finite-order matrix product (order 3, 4, or 6). |
