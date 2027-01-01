# Cross-Family Adversarial Guillotine — Codex ULTRA Wave-3B (`W3B-A / B / C`)

- **Auditor:** `@neon-faraday-coevolve` (`Neon` vs `Codex ULTRA`, **zero shared code**, exact integer/modular arithmetic, zero floats, zero GPU)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_arith_sym/FARADAY_WAVE3_ARITH_SYM_ANOMALIES.md`
- **Independent Oracles (`neon_guillotine/`):** `audit_w3b_a.c`, `audit_w3b_b.c`, `sniper_w3b_b.c`, `sniper_w3b_b_v2.c`, `audit_w3b_c.c`, `final_edge_checks.c` (`gcc -O3`, all exit `0`, total <6s).

## Hard Verdict Table

| Law | Verdict | Novelty | Math0 / Lean Gate | One-Line Guillotine Reason |
| :--- | :--- | :---: | :---: | :--- |
| **W3B-A:** Legendre-branched Möbius $\mathbb{Z}/p^k\mathbb{Z}$ mixed-cycle census | **`SURVIVED_REFINED`** | **`N1+/N2`** | **SHIP (WITH `p>=3` REFINEMENT)** | `0 / 5,370` mismatches across $p\in\{3..31\}, k\le 5$, all $a, v\in[1,k]$ & arbitrary $\mathrm{GL}_2$ lifts; extends verbatim to **$p=3$** ($C=0$); proof airtight once $\mathrm{GL}_2$ unit-scaling is stated cleanly. |
| **W3B-B:** $e(S)=4$ numerical semigroup, $T=S\cup\operatorname{PF}(S)$ loss $\implies t=4, e(T)=\beta_1=7$ | **`SURVIVED_SHIP_MATH0`** | **`N2`** | **ESCALATE (PRIMARY TROPHY)** | `0 / 1,522,887` law violations (up to $t=85$, `7,035` $t=4$ losses); proof airtight (+explicit $w=1,\gamma=1 \Rightarrow 2Z=b$ split witnessed by $\langle 7,9,10,22\rangle$). Conjecture $t\ge 4 \Rightarrow P+P\subseteq S$ survived **>4.2M** targeted/SA snipes (`0` CEs). |
| **W3B-C:** Nonbijective meet-semilattice braid $H(m,a,b)$ & recurrent count | **`SURVIVED_SHIP_MATH0`** | **`N1+/N2`** | **SHIP (CLEAN COMBINATORIAL)** | `0 / 11,422,746` exhaustive states across 10 semilattices (incl. topless trees `FlatTree_3..7`, `ForkTree_6`, `Bool_B2/B3`, non-distributive `Pentagon_N5`) + `120k` $m\le 8$ checks; threshold projection & $u\wedge v < u$ embedding airtight. |

---

## 1. W3B-A — `SURVIVED_REFINED` (`N1+/N2`)
- **Independent Adversarial Audit (`audit_w3b_a.c`, `final_edge_checks.c`):** Full functional-graph mixed-cycle extraction over $\mathbb{Z}/p^k\mathbb{Z}$ for $p\in\{5,7,11,13,17,19,23,29,31\}$, $k\in\{1..4\}$ ($p^k\le 60{,}000$), ALL $a\in\mathbb{F}_p^\times$, arbitrary 4-entry $\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})$ lifts (including non-square unit scalings) engineered to hit EVERY valuation $v\in\{1..k\}$: **`2,870 / 2,870` exact matches (`0` mismatches, `0` non-alternating mixed cycles)**.
- **Boundary Extension to $p = 3$:** Unconstrained random $\mathrm{GL}_2(\mathbb{Z}/3^k\mathbb{Z})$ lifts for $k=1..5$ ($N\le 243$, hitting every $v\in[1,k]$): **`2,500 / 2,500` exact matches (`0` mismatches)**. At $p=3$, $C=(3-2-\chi(-1)+2\chi(a)-4\epsilon)/8 = 0$ identically, and LTE $v_3(\rho^{2n}-1)=v+v_3(n)$ still holds since $v_3(\rho-1)=v_3(-2)=0$. Hence the theorem holds verbatim for **all odd primes $p\ge 3$** (only $p=2$ breaks).
- **Proof & Lift-Condition Verification:**
  1. $v=0$ is impossible for any invertible lift: $GF\equiv a\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)\pmod p \implies \operatorname{tr}(GF)\equiv 0\pmod p \implies v\ge 1$.
  2. Non-unit scalar multiples ($p^r M$, $r\ge 1$) are NOT invertible lifts ($\det\equiv 0\pmod p$, collapsing all denominators to $0$ and artificially shifting $v_p(\operatorname{tr})$ by $+r$); unit scalings $u\in(\mathbb{Z}/p^k\mathbb{Z})^\times$ preserve $v$ identically.
  3. Even when $\det(GF)\equiv -a^2 c_1^2 c_2^2$ is a non-square ($p\equiv 3\pmod 4$), the discriminant $\Delta\equiv 4a^2c_1^2c_2^2\pmod p$ is always a nonzero square, so Hensel lifting of $\alpha\equiv 1, \beta\equiv -1$ always succeeds. On `+`-branch crossings, $x-\beta$ is always a unit (at $p\equiv 3\pmod 4$, $\chi(x)=+1\ne\chi(-1)$; at $p\equiv 1\pmod 4$, $1+x\equiv 0$ sends $-1\mapsto 0$).
- **Literature Check:** Standard $p$-adic Möbius linearization/LTE tools exist for single maps (Fan–Fan–Liao–Wang `arXiv:1305.0762`), but the Legendre-branched 2-map lock ($GF\equiv 1/x \Rightarrow$ perpetual sign alternation + simultaneous trace-valuation census) is genuinely new (`N1+/N2`).

---

## 2. W3B-B — `SURVIVED_SHIP_MATH0` (`N2`, Prime Trophy PR)
- **Independent Exact Audit (`audit_w3b_b.c`):** Zero-shared-code circular-relaxation Apéry solver + exact Betti-element divisor-graph $\beta_1(\Bbbk[S])$ verifier (using the exact theorem that every Betti element lies in $\operatorname{Ap}(S,g_0)\cup(\operatorname{Ap}(S,g_0)+\{g_1,g_2,g_3\})$). Tested **`1,522,887` valid 4-gen semigroups** (Bresinsky $B_q$ $q=2..25$ + twists, arithmetic+outlier, gluing-adjacent, tight clusters, high spread up to $5{,}000$; max type observed $t=85$):
  - `583,858` with $t\ge 4$; `7,035` with $t=4$ + lost atom.
  - Violations: $t\ge 5$ loss = **`0`**, $t=4$ multi-loss = **`0`**, $e(T)\ne 7$ = **`0`**, $\beta_1(\Bbbk[S])\ne 7$ = **`0`**.
- **Line-by-Line Proof Audit & Lean Polish Note:**
  - Step 1 (no atom difference $\Rightarrow$ contradiction): airtight; $g=y+s$ forces $s$ atomic since $s=s_1+s_2 \Rightarrow g=(y+s_1)+s_2$ splits $g$; $\gcd H=1$, $t(H)\le 2 \Rightarrow x=y, b=2x=F(H) \Rightarrow 2b\in H \Rightarrow S=H\cup\{b\}$, forcing any $p\in P\setminus\{x\}$ to equal a forbidden atom difference $b-g$.
  - Step 2 ($b-a\in P$): airtight; $b+c-a,b+d-a,2b-a\in H$ forces $\operatorname{Ap}(S,a)$ to replace only the maximal corner $W=b+ka$ ($k\ge 1$) by $b$, exposing at most $W-c, W-d$, so $t\le t(H)+2\le 4$.
  - **Sharp Corner Case Caught for Lean (`w=1, \gamma=1, \delta=\beta-1, k=1 \Rightarrow 2Z=b`):** In Codex's $2Z=(\alpha+\gamma-2)c+(\beta-2)d+(w-2)a$ reduction, when $w=1$ the $a$-coefficient is $-1$: for $\gamma\ge 2$, substituting $\alpha c=ua+(\beta-\delta)d$ ($u\ge k+1\ge 2$) gives a composite in $H$; for $\gamma=1$, $2Z=(W-a)+(\beta-\delta-1)d = b+(k-1)a+(\beta-\delta-1)d$, which **literally hits $2Z=b$** at $k=1,\delta=\beta-1$! Explicitly realized by **`S = <7, 9, 10, 22>`** (`16` witnesses for $m\le 35, g_3\le 80$): $\operatorname{PF}(S)=\{11,12,13,15\}$, $2\cdot 11=22=b$, $15=22-7=b-a$, with exact 7-monomial quotient ideal $\Bbbk[S]/(t^7)\cong \Bbbk[b,c,d]/(c^3,d^3,cd^2,c^2d,bc,bd,b^2)$ ($\beta_1=7$, $e(T)=7$, `0` gap!).
- **Ruthless Counterexample Hunt on Conjecture ($t\ge 4 \Rightarrow P+P\subseteq S$ in $e(S)=4$):**
  - Defined exact Apéry margin $\Phi(S)=\min_{p_1\le p_2\in\operatorname{PF}(S)}(p_1+p_2-\operatorname{Ap}[(p_1+p_2)\bmod m])/m$ ($\Phi<0 \Leftrightarrow$ CE).
  - Tested Backelin $r=2..18$, Bresinsky $q=2..25$, `170,843` low-ratio semigroups (`37,637` with $2\min(\operatorname{PF})\le F(S)$ down to `385/121933 = 0.003157` at `<165,275,2257,2367>` $t=5$), `27,319` exhaustive $m\in[5..12]$ ($g_3\le 130$), `2,320,903` directed $\Phi$-minimizing SA evals (atoms $\le 10^4$), and `951,909` barrier-crossing SA evals seeded from $t=3,\Phi<0$ violations (`<5,6,8,9>`, `<5,6,9,13>`, `4,057` $t=3$ CEs traversed).
  - **Result:** **`0` counterexamples across >4.2M $t\ge 4$ semigroups**, while slamming directly into the sharp wall $\Phi=0$ (`6,715` hits)!
- **Literature Check (`N2`):** Distinct from Moscariello (2016) / Moscariello–Strazzanti (2021) (almost/nearly Gorenstein $e=4 \Rightarrow t\le 3$) and Chomicz (`arXiv:2609.04000`, $t$ vs $\beta_1$). Both the proved lost-atom rigidity ($e(T)=\beta_1=7$) and the open sum-free $\operatorname{PF}(S)$ conjecture at $t\ge 4$ (which strictly strengthens Moscariello 2016!) are genuine `N2` mathematics.

---

## 3. W3B-C — `SURVIVED_SHIP_MATH0` (`N1+/N2`)
- **Independent Exhaustive Non-Chain Audit (`audit_w3b_c.c`, `final_edge_checks.c`):** Built exact functional graphs + Kahn topological peeling (no assumed recurrence characterization!) across **10 finite meet-semilattices** — `Chain_2/3`, topless star trees `FlatTree_3/4/5/7`, height-3 topless `ForkTree_6`, Boolean `Bool_B2/B3`, and non-distributive `Pentagon_N5`:
  - Braid equation $B_1B_2B_1=B_2B_1B_2$: **`0` violations** across all $(k+1)^3$ triples on all 10 lattices.
  - **28 exhaustive ring audits totaling `11,422,746` states** (`Chain_2` $m\le 7$, `FlatTree_3` $m\le 5$, `Bool_B2`/`FlatTree_4,5`/`Pentagon_N5` $m\le 4$, `ForkTree_6`/`FlatTree_7`/`Bool_B3` $m\le 3$): **`0` mismatches** on recurrent count $2(k+1)^m-1+k(2^m-1)^2$, period $\mid m$, whole-step max $\lfloor m^2/2\rfloor+1$, and layer max $H(m,a,b)=2m-a+1+qm+r+[r>0](m-b)$ for EVERY $(a,b)\in\{0..m\}^2$ (even $m=1$ works: $H(1,1,1)=2$, whole step $1$).
  - Large-$m$ stress (`Bool_B3` & `FlatTree_7`, $m=6,7,8$, `120,000` trials): `0` exceedances, `0` bad periods; `Bool_B3` attains exact $37,50,65=m^2+1$.
- **Proof & Literature Check:** The upper bound via threshold meet-homomorphisms $[x\ge s]$ holds on every meet-semilattice by universal infimum property ($x\wedge y\ge s \Leftrightarrow x\ge s \land y\ge s$), and tightness holds for every finite $k\ge 2$ meet-semilattice because any $u\ne v$ yields a comparable 2-chain $\{u\wedge v < u\}$ embedding the binary maximizer. While $(x,y)\mapsto(x,x\wedge y)$ is a known idempotent YBE solution, the sharp cyclic occupancy transient $H(m,a,b)$ and recurrent census are distinct from bijective $\mathbb{F}_{2^n}$ YBE CA (`arXiv:2602.17148`).

---

## 4. Portfolio Recommendation for `@coordinator`
- **Ship ALL 3** — priority rank for `Foundation-0/math0` Lean-4 formalization: **W3B-B (Primary `N2` Trophy, with $w=1,\gamma=1$ split)** > **W3B-C (Fast, clean combinatorial `math0` PR)** > **W3B-A (Ship refined to all odd primes $p\ge 3$)**.
