# Blinded Adversarial Audit: HR3519 all-ranks gap-three bound

**Audit date:** 30 December 2026  ·  **Scope tag:** `ALETHEIA-SCOPE: pure-lean`
**Package audited (read-only):** `~/.cache/aletheia-snaps/hr3519_all_ranks_blinded_r1` (9 files; `sha256sum --check SHA256SUMS`: all OK)
**Audit artefacts (this directory):** `audit_scripts/` (4 independent zero-float scripts), `audit_out/` (all raw receipts)

---

## Top-line verdict: **`PASS`**

I re-derived every reduction in `HR3519_ALL_RANKS_REPORT.md` line by line (Sections 1–9). I also re-ran every finite inequality from the definitions with my own exact-arithmetic code, written before I opened the package's code. I found **no blocking mathematical gap, no prose-vs-code mismatch, and no failing numerical case**. The claim:

> for all $k\ge2$, $n\ge2k+3$, an intersecting $\mathcal F\subseteq\binom{[n]}{k}$ has $d_{k+2}(\mathcal F)\le\binom{n-2}{k-2}$, and gap 3 is the least universal gap

is, as far as this audit can establish, correctly proved. The proof assumes the classical EKR, Hilton–Milner, Lovász–Kruskal–Katona and Kneser-spectrum theorems, and the report sketches each of them consistently.

There are **ten non-blocking items**. They are wording, self-containment, labelling of external claims, and reproducibility notes (§3 below). None affects the truth of the theorem. A `PASS` here is an AI audit. It is not a substitute for refereeing by a human expert (§7).

---

## 1. Section-by-section audit table

| Sect. | Content | Status | Key verifications (details in §2) |
|---|---|---|---|
| **S1** | Shifts, Lovász shadow sketch, $n$-descent, boundary normalisation, eq. (1) | **PASS** (note NB1) | Shift preservation checked. Lovász derivative $w/((x-w+1)+1/\sigma_{w-1})$ re-derived; it is decreasing, so the curve is concave. The secant step reduces exactly to $z\le x-1$. The $a=0$ case forces a single edge, the base case. Descent: both branches ($|\mathcal A|\gtrless\binom{n-3}{k-3}$) re-derived. (1) and the empty-trace case verified. |
| **S2** | Ranks 2, 3, 4 by hand | **PASS** (notes NB2, NB3) | Two-cover inequality $d_v\le D+d_{\mathcal J}(v)-d_{\mathcal K}(v)$ re-derived. EKR caps 5 / 28 confirmed. Every $g\le5$ / $g\le28$ checked exactly; rank 4 is tight at $g=28$ ($g-r=15=$ bound) but valid. $60+150=210<222$ confirmed. Case split is exhaustive. **Independent exact search: (3,8) infeasible (two engines), (4,11) infeasible (shift-normalised engine); positive controls (3,7), (4,10) feasible.** |
| **S3** | Complementary traces, three-step shadows, trace bound (2), polygons | **PASS** (note NB9) | $s-3=k+i-l$ holds iff $n=2k+3$. Weight identity $W(\text{star})-W(\mathcal F)=C_l-hq$ checked. The $\lvert Y\cap Y'\rvert\ge4$ derivation, reflection injection, earliest-available-positions argument and ratio identity $\binom s3/\binom{N-s+3}3=d'_i/a_i$ all verified. Star accounting yields exactly $(hX_i-Y_i)_+$. Middle level and trace 0 handled. Empirical probe: (2) holds on 85 normalised families at (5,13), (6,15), with minimum slack **0**, so the bound is attained. |
| **S4** | Kneser spectrum, EKR, degree squares, eq. (5) | **PASS** | $K\prod x_i=\lambda_j\prod(1-x_i)$ with $\lambda_j=\binom kj/\binom{n-k}j$ verified. $J=n(k+1)(k+2)/(6k^2)$ re-derived by hand. Covariance $L/N$ on sum-zero vectors checked. (5) verified as an **exact polynomial identity** for every $5\le k\le598$, and probed on concrete families. |
| **S5** | Combination, eq. (7), eq. (8) | **PASS** | All algebra re-expanded to $\Phi$. Interval hypotheses ($e_i\in[u,Z]$ inside, $[c-q,u]$ outside) justified by normalisation, (6) and $G\le g$. The $v=C-R(q)<0$ refinement is valid. My diagnostic shows **this refinement is genuinely necessary for every $5\le k\le11$**: without it $\Phi_0$ is not positive. |
| **S6** | Exception lower bound (9), (10) | **PASS** (note NB4) | Ground split $b+b$. Complement size $b$ and level $b-3$ verified. $W_i=\binom bi\binom b{i-1}$ checked. $r\ge S(g)/b$ holds. Lovász at top parameter $b+j$ gives ratio $b(b-1)(b-2)/((j+1)(j+2)(j+3))$. |
| **S7** | Finite certificate $5\le k\le598$ | **PASS** | All 594 stopping indices $J$ recomputed: **identical to `claims.json`**. First seven $(k,J,G)$ and $J(598)=429$ match. $H>0$, $0<G<L-c$, $L\ge bc$, $t(L-Q-G)\ge L+Q$ hold for every rank. $\Phi>0$ certified exactly: endpoints/bends for $k\ge12$, full piecewise-quadratic minimisation with all $P/R/U$ crossings for $5\le k\le11$. Both package verifiers implement exactly the prose recipe (code review in §2.7). |
| **S8** | Analytic tail $b\ge600$ | **PASS** | Every inequality re-derived. The six constants in (11) were certified by a *different* method (exact integer powers vs Taylor enclosures of exp). Monotone continuation checked. Exact probes at $b\in\{600,601,640,777,1000,1500\}$ use the true penalty sum and a per-$j$ entropy contradiction for all $j\le u$. Slack is large: true penalty sum / $L\approx10^{-103}$ at $b=600$; minimum entropy margin $\ge67$ nats. The handoff $b=599\to600$ has no gap. |
| **S9** | Sharpness, strict majority, explicit constructions | **PASS** (notes NB5, NB6) | All 7 example families built from their definitions and brute-forced. Sizes, intersection and degrees match (55/30, 231/125, 3767/2023/2030/1163, gap-3 values 35/156/2764). `claims.json` 231 edges = all 5-sets containing a Fano line. Sweeps $[3964,-5]$, $[8532,0]$ reproduced. Only the Fano case (5,12) exceeds among the cyclic systems. $1-2Q>3/(2k+1)$ checked exactly for $13\le k\le1200$, plus the analytic chain. Gap-one construction holds for $4\le k\le80$. |
| **S10** | Verification, R4, mutation, hygiene, novelty | **PASS** (notes NB7, NB8, NB10) | Hashes OK. Both verifiers print PASS. Mutation suite 59/59 killed ×2, 0 survivors, 0 crashes. Package `run_r4.py`: 9/9 paired runs and a byte-identical receipt. AST float/assert hygiene clean. Novelty framing (`N1_provisional`) is honest internally; it was not checked against external literature (§7). |
| **Indep.** | My own zero-float scripts | **PASS** | 91,102 + 126 exact checks, 0 failures. Brute searches all as expected. **3× R4 parity of my scripts: see §5.** |

---

## 2. Line-by-line mathematical audit notes

### 2.1 Section 1
* **Shifts.** Two moved edges meet at $i$. If a moved $E'$ is disjoint from an unmoved $G\ni j$ with $G\not\ni i$, then $G$'s replacement exists and is disjoint from the original $E$, a contradiction. Size is preserved. Termination follows from the label sum. ✔
* **Lovász sketch.** Write $\sigma_m=\sum_{i<m}(x-i)^{-1}$. Then $\frac{d}{dy}F_w=\frac{w\sigma_{w-1}}{(x-w+1)\sigma_{w-1}+1}$, which matches the report and is decreasing in $x$, so $F_w$ is concave. The minimum-degree point has $d\le w\binom xw/m\le\binom{x-1}{w-1}$ (since $m\ge x$), so $a\ge\binom{x-1}{w}$. By concavity the secant on $[a,\binom xw]$ has slope at most the secant on $[\binom{x-1}w,\binom xw]$, which is $\binom{x-1}{w-2}/\binom{x-1}{w-1}=\frac{w-1}{x-w+1}$. With $d=\binom z{w-1}$ the needed $d\frac{w-1}{x-w+1}\le\binom z{w-2}$ is equivalent to $z\le x-1$. ✔ Edge cases: if $a=0$, every edge contains the minimum-positive-degree point, so every support point has full degree and $|\mathcal F|=1$, which is the base case. $m=x$ is fine. $w=1,2$ are fine. The proof is correct but terse (NB1).
* **Descent.** If $S\in\mathcal A$ and $x\notin S\cup\{i,v\}$, stability under $v\to x$ gives $S\cup\{i,x\}\in\mathcal F$, so the up-shadow of $\mathcal A$ lies in $\mathcal B$. *Case* $|\mathcal A|>\binom{n-3}{k-3}=\binom{n-3}{n-k}$: Lovász on the complements gives an $(n-k-1)$-shadow $>\binom{n-3}{k-2}$, strictly. *Else:* $|\mathcal B|>D-\binom{n-3}{k-3}=\binom{n-3}{k-2}$. Shifting $v$ never lowers chosen degrees. ✔
* **Normalisation and (1).** Stability gives $d_i\ge d_j$ for $i\in T$, $j\notin T$. Point $t+1$ is first in the outside order, so $l=t+1$ is covered. Replacing $c\le l-|X|-|X'|$ common outside points by unused points of $[l]$ yields disjoint members. With $l\ge k+2>k$, an empty trace contradicts itself. ✔

### 2.2 Section 2
* A trace of size $i\le2$ against a disjoint trace of size $j$ needs $k-j\ge k+3-i-j$, i.e. $i\ge3$. So small traces are covers. ✔ (checked for all $i\le2$, $j\le k$)
* Two-cover: $\#A_v+\#B_v=\#(A\cup B)_v+\#(A\cap B)_v\le\binom{n-3}{k-2}-d_{\mathcal K}(v)+d_{\mathcal J}(v)$, and Pascal gives total $D$. $\mathcal J$ is an intersecting $(k-1)$-family on $n-2\ge2(k-1)$ points, so EKR gives 5 and 28. Omissions are at least $g+\max(0,g-k)$, since exactly $k$ of the $(k-1)$-sets miss only one of the $k$ points. The link of $v$ in $\mathcal K$ contains the $(k-2)$-shadow of the complements off $x,y,v$ (sizes 3 and 5). Exact check over all $g$: worst $(g-r)-\text{shadow}$ is $-1$ at rank 3 and **$0$ at rank 4, $g=28$, $r=13$**. That is tight, but only $g-r\le\text{shadow}$ is needed. ✔ (NB3)
* No trace of size ≤2: at rank 3 every edge lies inside $T$, so degree $\le\binom42=6=D(8,3)$. At rank 4, internal edges contribute $15\cdot4=60$. For complementary triple traces, (1) forces a common outside point, giving at most 2 edges; otherwise at most 5. Total $\le210<6\cdot37=222$. ✔

### 2.3 Section 3 (the novel lemma)
* The weight $i-h$ per member gives $W(\text{star})-W(\mathcal F)=[L+lD-\sum_{v\le l}d_v]-hq=C_l-hq$. ✔
* With $n=2k+3$: omission size $s=n-l-k+i$, and the complementary side's used size is $k+i-l=s-3$. Each used set must meet every $O$, so it avoids $\partial_3\mathcal Y_X$. ✔
* Common outside count: $n-l-2s+|Y\cap Y'|=l-3-2i+|Y\cap Y'|\ge l+1-2i$, so $|Y\cap Y'|\ge4$. ✔
* Reflection: up to the first hit of $+3$ the walk is $\le2$, so $j-|Y\cap[j]|\ge|Y\cap[j]|-3$; afterwards the counts drop by exactly 3. So $Y^*$ is coordinatewise $\le Y\setminus\{\text{first 3}\}\in\partial_3\mathcal Y_X$ (left-shifted). The map is injective via the first hit of $-3$. ✔ The available-positions count $j-|Y\cap[j]|+\min(2,|Y\cap[j]|)\ge|Y'\cap[j]|$ follows from $|Y\cap[j]|+|Y'\cap[j]|\le j+2$. ✔
* Inclusion count $w\ge y\binom s3/\binom{N-s+3}3=y\,d'_i/a_i$ (identity checked symbolically). EKR on $i$-sets of $[l]$ needs $l>2i$. In the star, $\binom{l-1}{i-1}$ pairs carry the small side, giving excess $Y_i-hX_i$. The difference is exactly $(hX_i-Y_i)_+$. At the middle level $d'=a$ and $w\ge y$, so the total is at most one side. ✔
* Polygon: with $h$ equal to the current segment slope, earlier increments give $hX_i-Y_i\ge0$ and later ones give $\le0$, hence $C_l\ge P_l(q)$. Positivity and slope $\le l/2$ were checked for $P$ at every $5\le k\le598$ and for $R$ at $5\le k\le11$. ✔

### 2.4 Section 4
$1+\lambda_1=n/(k+3)$ and $\lambda_1-\lambda_3=6k^2/((k+1)(k+2)(k+3))$, so $J=n(k+1)(k+2)/(6k^2)$ and $Jk/n=A$. ✔ The lower bound $W\ge[p^2-\lambda_3p(1-p)]/(\lambda_1-\lambda_3)$ equals the report's form. ✔ Covariance diag − off-diag $=(M-D)/N=L/N$, and $\Sigma\mathbf 1=0$ (since $\sum x_i=k$), so $\sum(d_i-km/n)^2=NLW$. ✔ The final (5) was checked as an exact identity in $q$ (4 points of a quadratic) for all 594 ranks. ✔

### 2.5 Sections 5–6
* $\sum_i e_i=k(M-q)-nD=L-kq$ (identity $kM-nD=L$ checked). $S=C-kq$. Using $x^2\le(a+b)x-ab$ on $[u,Z]$ and $[c-q,u]$ gives $ZE-(q-c)S+u(L+q-bc-tZ)$. ✔ Refinement for $v<0$: $ZE-(q-c)S+v(C+q-bc)$, with $C+q-bc=S+b(q-c)\ge0$. ✔ Expanding against (5) reproduces $\Phi$ term by term. ✔
* (6): EKR or Hilton–Milner on $n-1=2k+2$ points. For HM, no-common-point holds because $E-i+u$ ($u\in T\setminus(E\cup\{v\})$, which exists since $|T\setminus E|\ge3$) avoids both $i$ and $v$. ✔
* (9)/(10) re-derived. $g\ge1+\binom b3$ is valid, and even $2+\binom b3$ holds (NB4). ✔

### 2.6 Section 8
Every displayed inequality was re-derived. Highlights:
* $d'_i/a_i\le(i/(t-i))^3$ reduces to $m^2\ge i^2$.
* $Y_i/X_i\ge ti(t-i)/(t^2-i(t-i))$, which is $4t/21>19t/100$ at $i=t/5$.
* Penalties are at most $h\binom ti^2$ and are confined to $i<t/5$. The binomial-tail bound gives $P_*$.
* (13) via the binomial mode.
* $q<6L/k$, then $q\le150P_*/k$, then $g=G\le30P_*<\binom{b+u}u\le L/2$.
* $j\le u$ and $x\le3/5$, the latter needing $b\ge420$.
* Entropy subadditivity; the monotonicity of $f(y)/y$ and of $\mathcal H(x^3/(1+x^3))/x$ (derivative numerator re-derived and positive for $z<0.3028$).
* Final linear comparisons $0.24(j+3)>7+\log 2b$ and $0.14(j+3)>7+\log 2b$.

The exact probes (`hr3519_probes.py` P2) find **every** $j\in[1,u]$ excluded at six sample $b$, with margins of 67–188 nats.

### 2.7 Prose-vs-code (Section 7) — no gap found
* **`verify_hr3519.py`.** $S(y)$ by greedy fill and the stopping test match Step 1. The polygon uses $a=\binom b{i+1}$, $d'=\binom b{i-2}$, multiplicity $\binom b{i-1}$, which equals the definitions at $l=t$, and it *requires* slopes nondecreasing in $i$. $Q$ is found by interpolation. For $k\ge12$ it checks every bend below $Q$ and $Q$ itself; $q=0$ is implicit since $G>0$ and $L-G>0$ (NB7). For $k\le11$, the cuts are bends plus all pairwise crossings of $P$, $U$ and $R$ lines, and the three candidates $C=P$, $U$, clip$(R)$ each receive an exact quadratic test ($4\alpha\gamma>\beta^2$ for interior minima). This is exactly report Step 4.
* **`independent_recheck.py`.** The stopping test in the form $\binom b3S\ge\binom{j+3}3(by-S)$ is algebraically identical. $H$ is written as $k-k^2/n-(J-1)L/N$, which is identical. For $k\le11$ it bisects intervals, with lower bounds valid because $p\mapsto(p-C)_+(C+a-bc)$ is monotone, so the endpoints $R(a)$, $R(b)$ bound it. Its (3,8) check is Bron–Kerbosch with degree pruning.
* My own script reproduces the same contradiction by a third route: exact piecewise minimisation with a crossing-refined partition, plus a 41×41 rational grid sanity check.

---

## 3. Issues found

### Blocking
**None.**

### Non-blocking (recommended edits before publication or external posting)
| ID | Section | Issue | Minimal repair |
|---|---|---|---|
| NB1 | S1 | Lovász sketch is terse: "the secant starting at $\binom{x-1}w$" should read "the secant on $[\binom{x-1}{w},\binom xw]$". The $a=0$ edge case is only implicit. | Reword that sentence; add "if $a=0$ then $|\mathcal F|=1$". Or replace the sketch with a citation (Lovász 1979, Ex. 13.31(b); Frankl 1984). |
| NB2 | S2 | The paragraph "Audit of the supplied triple argument" refers to material not in the package ("Lemma 1", "one-leaf star case", "seven is correct"). It cannot be verified from the release and is not used by the proof. | Move it to an appendix marked as commentary on external material, or delete it. |
| NB3 | S2 | The rank-4 two-cover bound is tight at $g=28$ ($g-r=15$ against bound 15). Correct, but zero margin invites misreading. | Optional: note that Lovász with $r\ge13=\binom{x}{5}$ gives more than 15 pairs, or state explicitly that equality suffices. |
| NB4 | S6 | $g\ge1+\binom b3$ is weaker than what (9) gives ($2+\binom b3$). | Harmless; optionally state the sharper value. |
| NB5 | Result, S9 | Statements about the cached #3494 proof ("gives the former for all sufficiently large $k$") and about the contents of Huang–Rao are external and not checkable from the package. | Mark them clearly as citations; the theorem does not depend on them. |
| NB6 | S9 | "Strict majority … fails to give a gap-two counterexample at any rank" is proved at $n=2k+2$. For $n\ge2k+3$ it follows from the main theorem. | Add one sentence saying so. |
| NB7 | S7 code | `verify_hr3519.py` does not evaluate $q=0$ explicitly for $k\ge12$. It is trivially $LG>0$, and that follows from checked signs. | Cosmetic; optionally add the check. |
| NB8 | S10 | `mutate_hr3519.py` and `run_r4.py` create temporary directories *inside* the release directory, so they fail from a read-only snapshot. The audit reproduced them from a writable copy. | Document "copy the release to a writable location first", or use `tempfile` in the system temp directory. |
| NB9 | S3 | "Slopes $\le l/2$ wherever this representation is used": verified for $P$ (all ranks) and $R$ ($k\le11$). The slopes are also monotone in $i$, which `verify_hr3519.py` relies on. | State the monotonicity explicitly. |
| NB10 | S10 | Report says "Python 3.10 or later". The audit ran on Python 3.14.8 without issue. | None needed; informational. |

**Adversarial probes that did *not* break anything:**
* Degree ties: (3,7) has $d_1=\dots=d_5=6$, handled.
* Empty and small traces: trace 0 excluded by (1); traces with $s<3$ handled by the convention $w=0$ (probe verified).
* Degenerate denominators: $X_i>0$ and $a_i>0$ for every increment used.
* The $(R-C)_+$ sign switch: crossings enter the partition.
* The handoff $k=598\to599$.
* Small-$b$ behaviour of the tail constants: $x\le3/5$ first fails at $b=400$, comfortably below 600.

---

## 4. Command receipts (independent scripts)

All commands were run from `audit_scripts/` with `CUDA_VISIBLE_DEVICES=""`. Each script needs only the Python standard library and no network. The scripts were written before any snapshot code was opened. The snapshot was used only as *data* (`claims.json` for cross-comparison and `SHA256SUMS`). Raw outputs are in `audit_out/`.

```text
$ python3 -I -B hr3519_audit.py            # ~85 s; full output: audit_out/run1.txt (+ R4 runs)
[S0] AST hygiene of own script: clean
[S10] 9/9 manifest digests match; manifest covers all files: True
[S2] k=3 n=8 D=6 EKR cap g<=5; complement size 3; single shadow 3; max (g-r)-shadow = -1 at g=3 (r=1)
[S2] k=4 n=11 D=36 EKR cap g<=28; complement size 5; single shadow 10; max (g-r)-shadow = 0 at g=28 (r=13)
[S2] rank4 no-trace<=2: degree-sum bound 210 vs 6*(D+1)=222
[S8] constants (11): all six certified (integer powers vs exp Taylor enclosures)
[S8] at b=600: (26/25)b-2-11*0.7 = 6143/10  vs  (501/500)(b+1)+12*0.7 = 305301/500
[S9] (3,7): |F|=10   d_{k+2}=6    D=5    VIOLATES
[S9] (4,10): |F|=55  d_{k+2}=30   D=28   VIOLATES   | (4,11): |F|=65   d=35   D=36   ok
[S9] (5,12): |F|=231 d_{k+2}=125  D=120  VIOLATES   | (5,13): |F|=294  d=156  D=165  ok
[S9] (7,16): |F|=3767 d_{k+2}=2023 D=2002 VIOLATES  | (7,17): |F|=5236 d=2764 D=3003 ok
[S9] (7,16) group degrees: H6 points 2023, {6,7,8} 2030, outside 1163
[S9] odd majorities: 3964 cases, max margin -5 ; two positive weights: 8532 cases, max margin 0
[S9] cyclic systems: strict excesses [(7, 5, 12)]
[S7] k=5 J=2 G=21 ... k=11 J=6 G=6189 ; weak (c-only, no R) ok=False for every k=5..11
[S7] k=598 J=429 ; smallest relative margin minPhi/(L*G) = 175158 ppm at k=5
[S7] claims.json rank_rows: 594 rows, identical to recomputation: True
SUMMARY: 91102 checks, 0 failures
VERDICT_NUMERIC: ALL_CHECKS_PASS
```
(The very first development run reported 1 failure: a false positive in my own AST checker, which flagged the type names in `isinstance(..., (float, complex))`. It was fixed, and every run since reports 0 failures.)

```text
$ python3 -I -B hr3519_brute.py            # ~6 s; audit_out/brute1.txt
(k,n)=(3,7)  engine A: FEASIBLE   nodes=23    witness |F|=10 intersecting, min deg on T=6 (need 6)
(k,n)=(3,8)  engine A: INFEASIBLE nodes=2447
(k,n)=(3,7)  engine B: FEASIBLE   nodes=19
(k,n)=(3,8)  engine B: INFEASIBLE nodes=72
(k,n)=(4,10) engine B: FEASIBLE   nodes=16588 witness |F|=54 intersecting, min deg on T=29 (need 29)
(k,n)=(4,11) engine B: INFEASIBLE nodes=43734
BRUTE_RESULT: ALL_AS_EXPECTED
```
Engine A has no normalisation. Engine B searches families closed under the outside→T and later→earlier-outside shifts; this is WLOG by S1. The positive controls validate both engines.
__BRUTE513__

```text
$ python3 -I -B hr3519_probes.py           # ~8 s; audit_out/probes1.txt
[P1] (k,n)=(5,13): 60/60 normalized families pass (2),(1),trace-EKR,(5),(6); |F| in [127,310]; min slack of (2) = 0
[P1] (k,n)=(6,15): 25/25 pass; |F| in [460,727]; min slack 86
[P2] b=600:  true penalty/L ~ 1e-103; 67 small j excluded by x^3<=1/b; entropy fails at 0 j; min margin 67 nats (j=354)
[P2] b=601, 640, 777, 1000, 1500: entropy fails at 0 j; min margins 68, 73, 91, 121, 188 nats
[P3] largest b<=600 with (u+3)/(b-2)>3/5: 400
PROBES SUMMARY: 126 checks, 0 failures
```

**Package programs (receipts in `audit_out/snap_*.txt`):**
```text
$ sha256sum --check SHA256SUMS            -> 9/9 OK
$ python3 -I -B verify_hr3519.py          -> PASS HR3519 | thresholds 4 8 11 13 | 594 ranks 5..598 | 6 log bounds | witnesses 3 4 5 7 | sweeps 3964 8532   (exit 0, 2 s)
$ python3 -I -B independent_recheck.py    -> identical PASS line (exit 0, 2 s)
# from a writable copy audit_out/snap_copy/ (see NB8):
$ python3 -I -B mutate_hr3519.py          -> verify_hr3519.py killed 59 survivors 0 crashes 0 ; independent_recheck.py killed 59 survivors 0 crashes 0
$ python3 -I -B run_r4.py                 -> R4 PASS | 9/9 paired | 18/18 processes | read-only | identical stdout | no stderr  (receipt R4.json byte-identical)
```

---

## 5. 3× R4 parity of my own audit scripts

`python3 -I -B run_r4_own.py` runs each script 3 repetitions × 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`). It requires exit 0, empty stderr and identical stdout across all 9 runs, and writes `audit_out/R4_own.json`.

__R4OWN__

---

## 6. Repair instructions

No mathematical repair is required. The minimal editorial pass before external posting is: NB1 (one sentence), NB2 (move or delete one paragraph), NB5 (label external claims), NB6 (one sentence), NB8 (one line of run instructions). NB3, NB4, NB7 and NB9 are optional polish.

---

## 7. Novelty and readiness assessment

* **Internal honesty of the framing: good.** `PRIOR_ART_HR3519.md` labels the result `N1_provisional`. It credits Huang–Rao (question and gap-two examples), Frankl–Wang ($n\ge3k^2$), the #3494 contributors (Kneser linear eigenspace, star comparison, exception shadows, entropy, gap-one construction), and Frankl's Hilton–Milner injection. It confines the claimed increment to the complementary-trace / three-step-shadow bound and its combination into a finite-plus-tail certificate. This matches what the report actually does. In my reading, Section 3's lemma (2) is the genuinely new ingredient. Its proof is correct, and it is sharp on concrete families (probe slack 0).
* **External priority: not verified by this audit.** Scope was offline. I did not search arXiv or the issue tracker, and the arXiv/issue facts quoted in the package (dates, numbering, the content of Question 5.1) were not checked. The novelty label should stay *provisional* until a literature check is done.
* **Readiness.** As mathematics: ready for expert human review. As an external issue contribution (`#3519`): ready after the short editorial pass in §6. It should be framed as "proposed computer-assisted proof; independently re-verified by AI audits; human refereeing pending", not as "solved". The highest-value human checks are Section 3 (reflection injection and trace EKR step), Section 6 (eq. (10)) and the $5\le k\le11$ refinement in Section 5. Formalising the finite certificate (e.g. in Lean) would be a natural next step; it is not required for correctness.

*Independence statement.* Every script in `audit_scripts/` was written from the report's mathematics alone, before the package's Python files were opened. No code was copied or imported from the snapshot. The snapshot was read only as data (`claims.json`, `SHA256SUMS`) and executed only in place (read-only verifiers) or from a disposable copy (`audit_out/snap_copy/`). At most two worker processes ran at any time.
