# Cross-Family Proof-Check & Prior-Art Guillotine: Miracle 1 & Wave-2A (`LPI-490`)

- **Referee:** `@unseen-skeptic-neon` (`Neon` vs `Codex ULTRA`, zero-shared-code pure-stdlib Python `neon_proofcheck_all.py`, zero GPU).
- **Targets:** `MIRACLE1_ANALYTIC_BREAKTHROUGH.md` (Primary `math0` PR Gate) & `FARADAY_WAVE2_PDE_ALG_ANOMALIES.md` §A, §C (Wave-2A Trophy #3 Candidate).

## Hard Gate Verdict Table

| Theorem / Claim | Verdict | Novelty | Proof Audit | Prior Art & Sharpness Summary |
| :--- | :--- | :---: | :---: | :--- |
| **Miracle 1:** Signed split-shift $T=R^{-1}u+Rv$: $L_j$ Lyapunov, $\mathbb{Q}^d$ periodicity, exact $\mathbb{Q}(\sqrt{17})^7$ contracting non-locking orbit, siphon & mixed blocks | **`SURVIVED_SHIP_MATH0`** | **`N2`** *(package)* / `N1` ($L_j$) / `N0` ($\mathbb{Q}^d$) | **0 errors** (all steps & exact $\mathbb{Q}(\sqrt{17})$ arithmetic independently verified) | $L_j$ functionals alone appear as conserved integrals of reversible tropical periodic Toda (Takagi 2014 `1401.3395` Lem. 5); here $T$ is non-monotone/dissipative with strictly increasing $L_j$ + exact irrational contraction rate $h=(\sqrt{17}-3)/2$. **PR scope guard:** rotation band on $\mathbb{Q}^d$ remains open (honestly stated). |
| **Wave-2A Anomaly C:** Abelian Cayley $\beta_1(G;\mathbb{Q})>0$ at augmented Forman curvature $F\ge -1 \iff C_\ell[K_t]\ (\ell\ge 4),\ C_\ell^2\ (\ell\ge 7),\ C_3\square C_3$ | **`SURVIVED_SHIP_MATH0`** | **`N2`** | **0 errors** (trivial + nontrivial character proofs airtight; 2 minor Lean-expansion notes) | Forman (2003) Bochner vanishing gives $F>0\implies\beta_1=0$; this classifies the *negative-curvature threshold* $F\ge -1$ over all finite abelian groups! Verified beyond $n\le 24$ through $n=27$ (`4,411` graphs, `0` $\mathbb{Q}\ne\mathbb{F}_2$). **New sharpness witness:** non-abelian $A_4$ ($n=12$) breaks it via the **cuboctahedron** ($F\equiv -1, \beta_1=5$)! |
| **Wave-2A Anomaly A:** Signed copy flow $(Gy)_v = y_{v+\mathbf{1}_{\{y_{v+c}>0\}}e}$ settles in $L-1$ steps ($G^{2L-1}=G^{L-1}$) on all finite abelian groups & all $\mathbb{R}$ inputs | **`SURVIVED_SHIP_MATH0`** | **`N1`/`N2`** | **0 errors** (`1,750/1,750` real/tie checks pass; 1-line non-wall closure note) | Distinct from linear/additive abelian CAs and Rule 184; backward wall-speed induction is sharp, short, and Lean-ready (commutation strictly required: $A_4$ takes $9 > 3-1$). |

---

## 1. Primary Gate: `MIRACLE1_ANALYTIC_BREAKTHROUGH.md` (`SURVIVED_SHIP_MATH0`)

### 1.1 Independent Line-by-Line Proof & Exact-Arithmetic Verification
1. **Theorem 1 ($L_j(Tx) \ge L_j(x)$, $1\le j\le \lfloor d/2\rfloor$):** Checked algebraically for all $d\ge 2$ (including $d=2,3$ boundary). With $F=RT$, $F_i = x_i - v_i + v_{i-2}$ gives exact telescoping on consecutive gap-2 pairs in $S$, leaving $-v_i$ only on $D=\{i\in S: i+2\notin S\}$. Moving each $i\in D$ with $v_i>0$ to $i+1$ cannot collide with or touch $S$ or another moved site (since $i+1, i+2\notin S$ and $i-1\notin S$), yielding an independent $j$-set $S'$ with $x(S') = x(S)-\sum_{i\in D}v_i \le F(x)(S)$. **Airtight.**
   - *Strictness & $U_j$ two-way witnesses:* Independently verified for all $d=4..11$ and $1\le j\le\lfloor (d-1)/2\rfloor$ (`0` failures).
2. **Section 2 ($\mathbb{Q}(\sqrt{17})^7$ Contracting Non-Locking Trajectory):** Built independent exact $\mathbb{Q}(\sqrt{17})$ arithmetic (`Q17(a,b)` over `Fraction`, zero floats in branch logic) and verified:
   - $h = (\sqrt{17}-3)/2 \in (0,1)$, $h^2 = 2-3h$, and $x^{(0)} = X_0(1/4)$ matches `(10, 5+√17, -4, 17-√17, 16, 16, 20)/8` identically.
   - All 21 differences $x_i - x_{i+1}$ across $r\in\{0,1,2\}$ satisfy the exact weak signs at $s=0$ and strict signs at $s=1/4$ (`++--0-+`, `-+0++++`, `-+-+--+`), certifying branch constancy on the entire segment $s\in(0, 1/4]$.
   - Exact algebraic identities $A(X_0(s))=X_1(s)$, $A(X_1(s))=X_2(s)$, $A(X_2(s))=X_0(hs)$ confirmed at multiple exact $s\in\mathbb{Q}$.
   - Limiting orbit $T^t b_0$ has exact period `21`; exact sup-norm at $t=126\to 129$ satisfies $\|T^{129}x^{(0)} - R^3 T^{126}x^{(0)}\|_\infty = (1-h)h^{42}/2 \approx 6.536\times 10^{-12} < 10^{-11}$ (explaining why float64 tolerance tests cannot distinguish contracting irrational rays from exact locks!).
3. **Section 3 (Finite-State $\mathbb{Q}^d$, Siphon, Mixed Blocks):** Rational floor-monotone composition bound $\binom{M+d-1}{d-1}$ is airtight; independently verified exact $A^3 X(P,Q) = X(P+\delta, Q-\delta)$ ($\delta=\min(3e, Q-b)$), transient $3\lceil(Q-b)/(3e)\rceil$, and open-basin mixed-block collapse $A^k(y_1)=y_1$ ($d=8, k=3$).

### 1.2 Prior-Art & `math0` PR Framing
- **Prior art:** Takagi (`arXiv:1401.3395`, Lemma 5) uses the independent-set minimums $L_j$ as *conserved* integrals of reversible tropical periodic Toda on even rings (`N1` for $L_j$ alone). No match exists for the non-monotone dissipative split-shift $T=R^{-1}u+Rv$, its strict Lyapunov inequality $L_j(Tx)\ge L_j(x)$, or the exact $\mathbb{Q}(\sqrt{17})^7$ contracting non-locking orbit (`N2` package).
- **Lean 4 PR boundary:** Ship the 4 fully proved theorems ($L_j$ monotonicity, $\mathbb{Q}^d$ eventual periodicity, $\mathbb{Q}(\sqrt{17})^7$ non-locking counterexample, siphon + mixed-block families); explicitly keep the $\mathbb{Q}^d$ universal rotation band `[⌈d/3⌉, ⌊d/2⌋]` marked open.

---

## 2. Secondary Gate: Wave-2A Anomalies C & A (`SURVIVED_SHIP_MATH0`)

### 2.1 Anomaly C — Abelian Cayley Curvature $F\ge -1$ Classification (`N2`, Trophy #3 Prime!)
- **Exact Proof Audit (Zero Gaps):**
  - Curvature conversion $F(0,x) = 4-2(q-1)+3(r(x)-2) \ge -1 \iff r(x) \ge q - p$ ($p=\lfloor(q+1)/3\rfloor$) holds for all 3 residues of $q\bmod 3$.
  - **Trivial character ($\chi=1$):** $P\le p$ and $2P\ge q-p$ force $q\in\{3p-1, 3p\}$ and $P=p$ (using parity $2P\ge 2p-1 \implies P\ge p$). At $q=3p$, $x+A_0=A_+$ forces $A_0$ to be a subgroup of size $p$ and $C_\ell[K_p]$ ($\ell\ge 4$). At $q=3p-1$, all-$p$-maximizers gives $p$ distinct differences in $A_0$ (contradicting $|A_0|=p-1$), leaving a unique sub-maximizer $y$ with $x-y=y\implies x=2y$ for every maximizer, forcing $p=2$ and $C_\ell^2$ ($\ell\ge 7$, since $\ell=6$ gives wraparound triangle $2y+2y=-2y$).
  - **Nontrivial character ($\chi\ne 1$):** $r(x)\le 2|A\setminus Z|\implies |A\setminus Z|\ge p\implies |Z|\le q-p$. On $Z$, swapping summands (or averaging over $z+Z=Z$ via $|Z|f(z)=0$ over $\mathbb{Q}$) forces $f|_Z=0$. Partitioning $A\setminus Z$ by $c(x)=f(x)/(1-\chi(x))$ satisfies $c(-x)=c(x)$ and $q-p\le r(x)\le\min(2|D|, |D|+|Z|)$, killing $k\ge 3$ and $q=3p+1$ ($2p < 2p+1$), leaving exactly two classes of size $p$ and $|Z|\in\{p-1,p\}$.
  - **Two Lean-Formalization Polish Notes (Non-Blocking):** (i) In $D\cup Z = \langle D\rangle$, explicitly include the 2-line cardinality step: any extra coset $z+\langle D\rangle \subset (D\cup Z)\setminus\langle D\rangle \subseteq Z$ would give $|Z|\ge |\langle D\rangle| \ge p+1 > p$, contradiction. (ii) Note explicitly that $|Z|f(z)=0\implies f(z)=0$ uses char $0$ ($\mathbb{Q}$).
- **Beyond-$n\le 24$ Independent Verification (`neon_proofcheck_all.py`) & New Non-Abelian Sharpness Witness:**
  - Exhaustively checked `C2^4, C4^2, C2^2×C4` ($n=16$), `C5^2` ($n=25$), and `C3^3, C3×C9, C27` ($n=27$): **`4,411`** connected $F\ge -1$ abelian Cayley graphs — **100%** of $\beta_1>0$ cases belong to $\{C_\ell[K_t], C_\ell^2\}$ (`C3^3`: `0` hits; `C5^2`: 12 masks of $C_5[K_5]$; `C27`: $C_{27}, C_{27}^2, C_9[K_3]$), with **ZERO** $\mathbb{Q}\ne\mathbb{F}_2$ torsion discrepancies (`Q!=F2 = 0`).
  - **NEW SHARPNESS WITNESS (Commutativity Strictly Necessary at $n=12$):** Sweeping non-abelian `Q_8, A_4, Dic_3, C_3×S_3` uncovered **`6` masks on $A_4$** (e.g. $S=\{(0231),(0312),(1203),(2013)\}$, $d=4$): every edge lies in exactly `1` triangle $\implies F \equiv -1$, `|V|=12, |E|=24, |T|=8`, `6` empty squares — **isomorphic to the cuboctahedron with $\beta_1(\mathbb{Q})=\beta_1(\mathbb{F}_2)=5$**, breaking the 3-family abelian classification at the smallest non-dihedral non-abelian group!
- **Prior art:** Forman (2003) Bochner vanishing gives $F>0\implies \beta_1=0$, and Sreejith/Samal/Jost–Münch study augmented Forman curvature on networks/complexes; no published theorem classifies all finite abelian Cayley graphs with $\beta_1>0$ down to $F\ge -1$ (`N2`, super clean Lean 4 candidate!).

### 2.2 Anomaly A — Signed Copy Flow $G^{2L-1} = G^{L-1}$ (`SURVIVED_SHIP_MATH0`)
- **Proof Audit:** Frame change $y_v(t)=x_{v-ta}(t)$ gives $s_v' = s_{v+s_{v+c}e}$ exactly. At a wall $v$ of speed $1$ (resp. $0$), `(0,0)` (resp. `(1,1)`) cannot produce $s_v(t)=1$ (resp. $0$), and `(1,0)` kills the wall; `(0,1)` forces $v+c$ to be a wall of the same speed at $t-1$, propagating $s_{v+rse}(t-r)=s$ cleanly. **1-line Lean closure note:** once all *walls* in a non-constant row $R$ share speed $s\in\{0,1\}$ at $t\ge L-1$, every *non-wall* $u\in R$ ($y_u=y_{u+e}$) satisfies $y_u'=y_u=y_{u+e}$ regardless of $s_u$, so the entire row translates by $s$ forever.
- **Verification:** `1,750/1,750` random real, heavy exact-zero tie, and distinct-tag runs across 7 abelian groups (including $g=1$ cyclic `C7, C11` and sheared multi-row `C3×C5, C4×C4, C2×C2×C5`) passed $G^{2L-1}=G^{L-1}$ with `0` failures.
