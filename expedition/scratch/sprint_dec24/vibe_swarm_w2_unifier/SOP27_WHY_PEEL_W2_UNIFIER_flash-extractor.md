# SOP27_WHY_PEEL_W2_UNIFIER.md

**SOP-25 × SOP-27 Recursive Why-Peel + T1–T4 False-Bedrock Sieve** on the Universal $W_2(\mathbb{F}_p)$ Obstruction Split Theorem and the B→D transfer
**Executor:** `flash-extractor` (bare-operator extractor), swarm `clock-hodge-w2-unifier`
**Date:** 2026-12-31 (UTC) · **Workdir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_w2_unifier`
**Inputs sieved:** `SWARM_W2_UNIFIER_REPORT.md` (SHA-256 `245d1767a85c7fa088b168cfd1e4799fccf97e171c5d20126190a10ed4f5b433`, astra-unifier) and `BARE_OPERATOR_W2_MATRIX.md` (SHA-256 `d2280e7130f53172a9b0b7979bae39be695e814882549ba051c2ad0e3550fc5d`, flash-extractor).
**Method:** every bedrock claim is peeled recursively ("why?") until it rests on (i) a one-line algebraic certificate, (ii) an exact-integer numerical check, or (iii) a flagged counterexample. Each chain then undergoes **T1** finite-range check, **T2** basis/Teichmüller-lift swap, **T3** dual/cotangent-complex flip, **T4** true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`. All numerics: Python 3 exact `int` arithmetic, zero floats, `PYTHONDONTWRITEBYTECODE=1`, run from `/tmp` (workdir PYCACHE=0 verified).

---

## Chain 1 — Why does fixed-matrix vs varying-matrix $J$ split gauge canonicality?

**Peel.** Why is the defect class canonical under gauge changes? → Because a gauge change $u$ (correction of the *unknown* in its affine fiber) enters the divided residual only through $Ju$: $F(\hat x+pu,\hat\lambda+pa)/p \equiv b + Ju + Da \pmod p$, since $(pR)^2 = 0$ kills all double corrections. So gauge differences lie exactly in $\operatorname{im}J$ and the class $c = qb \in H^1(C) = V/\operatorname{im}J$ descends. Why does varying the *matrix* behave differently? → The matrix is an **external parameter** $\lambda$, not an unknown: its corrections enter through $D = d_\lambda F$, and the projected map $\delta = qD : P \to H^1(C)$ moves the class inside $c + \operatorname{im}\delta$. The class is canonical only in the quotient $H^1(C)/\operatorname{im}\delta$ (parameters treated as unknowns). Hence: **fixed-matrix gauge canonicality** = descent mod $\operatorname{im}J$ (always holds); **varying-matrix** = $\delta \ne 0$, class varies in $c+\operatorname{im}\delta$, canonical only mod $\operatorname{im}\delta$. This is exactly the report's §1.1–1.3 machinery ($J$ = unknown-tangent, $D$ = parameter-tangent, $\delta = qD$).

**T1 (finite range).** Verified on every pillar instance in `BARE_OPERATOR_W2_MATRIX.md` §8 (9 check groups) plus this sieve: operator-lift changes satisfy $E' - E = J_{\text{op}}(X)$ exactly (D, mod 9, §19 witness) and $W' - W = J_{\text{pow}}(X)$ (B, $(2,13)$, 28392/28561 nonzero directions).

**T2 (basis / Teichmüller-lift swap).** Basis swap (conjugation): Smith valuations of $M^\pi - I$ invariant under 40 random $GL_2(\mathbb{Z})$ conjugations at $(1,5),(2,13),(3,13)$; rank($E$) and char poly invariant under 30 random conjugations mod 9 in D. Lift swap: Teichmüller lift $[2] = 2^{13} \equiv 80 \pmod{169}$ (checked $80^{12}\equiv 1$); companion lifts $m = 2, 15, 80$ all have residual $\begin{pmatrix}0&1\\1&2\end{pmatrix} \bmod 13$, same $\pi = 28$, but ranks $0, 2, 2$ — the **class** stays canonical mod $\operatorname{im}(J_{\text{op}})$ while the **rank** moves.

**T3 (dual/cotangent flip).** $H^0(C^*) = \ker J^*$ = detector space; $c \ne 0 \iff \exists \ell \in \ker J^*$ with $\ell(c) \ne 0$ (basis extension). Verified in all pillars (Chain 5 below).

**T4 verdict: TRUE BEDROCK** — certificate = the one-line affine expansion (report §1.3 proof) + exact identities $E'-E = J_{\text{op}}(X)$, $W'-W = J_{\text{pow}}(X)$ verified numerically. The split is not a failure of gauge invariance; it is the $J$ vs $D$ (unknown vs parameter) distinction.

## Chain 2 — Why do Pillar A flips change residual *presentation* rather than level-2 lifts?

**Peel.** Why is a flip not a lift change? → A flip $ubc, ude \mapsto u(b\oplus d)c, ud(c\oplus e)$ preserves the residual tensor ($F(S') \equiv F(S) \bmod 2$, verified on 200 random integer trials + the (2,2,3) instance) but **replaces the decomposition** $S \to S'$, hence replaces the complex $C_S = [U \xrightarrow{J_S} V]$ by $C_{S'}$ with $J_{S'} \ne J_S$ (tangent ranks 11 → 12 on the (2,2,3) witness). The residual *solution* is unchanged; the *presentation graph* edge $s \to t$ carries different cokernels $H^1(C_s), H^1(C_t)$. Why can't classes be subtracted? → They live in different vector spaces; comparison exists only through a transport $\tau_e$ or in the common quotient $V/(I_s + I_t)$ where the two classes coincide (report §2). A level-2 lift change, by contrast, keeps one complex and moves the class inside $c + \operatorname{im}\delta$.

**T1.** Flip law $F(S') - F(S) = 2u[dc - (b\odot d)c - d(c\odot e)]$ over $\mathbb{Z}$: 200/200 random trials + exact (2,2,3) instance. Switch criterion $w + H \in P_s \triangle P_t$ (report §1.2.2) instantiated on the (2,2,3) witness.

**T2.** Basis swap on a shared leg ($GL_2(\mathbb{F}_2)$ changes) is itself a flip composite (report §2) — presentation-level, not lift-level; verified via the flip law covering all of $GL_2(\mathbb{F}_2)$.

**T3 (dual/cotangent flip) — executed on the (2,2,3) masks witness** (leg sizes $(2,2,3)$, $\dim V = 12$, flatten $6i+3j+h$): terms $(3,3,1),(3,1,3),(1,3,5)$, target mask 679. Bit-plane carry: $K = 73$ before, $8$ after flip to $(3,2,1),(3,1,2),(1,3,5)$; tangent rank $11 \to 12$ (full). Dual detector = all-ones mask 4095: annihilates every old partial (each product has ≥2 even-weight factors) and pairs $\langle 4095, 73\rangle = 1 \bmod 2$ (carry weight 3, odd) — obstruction detected; after the flip the image is full rank 12, the detector dies, obstruction destroyed. Flip law over $\mathbb{Z}$ re-verified on this exact instance.

**T4 verdict: TRUE BEDROCK** — certificate = flip law + mod-2 preservation + $J_S \ne J_{S'}$ (ranks 11 vs 12) + common-quotient coincidence; flips are presentation-graph edges requiring transport, never level-2 lifts.

## Chain 3 — Why is the defect *class* canonical but the *rank* not (Level 2)?

**Peel.** Why is the class canonical? → Chain 1: lift changes move the defect by exactly $\operatorname{im}(J_{\text{op}})$. Why is the rank not? → Rank is not a function of the class in $\operatorname{coker}(J_{\text{op}})$: $\operatorname{im}(J_{\text{op}})$ contains matrices of different ranks, so adding an image element can change rank while fixing the class. Sharpest demonstration: at $(p,n) = (3,3)$ the translation-lift defect $E$ itself lies **in** $\operatorname{im}(J_{\text{op}})$ (augmented rank $[J_{\text{op}} \mid E]$ = rank $J_{\text{op}}$ = 3), so **all 27 attainable carries have the same class $0$** in $\operatorname{coker}(J_{\text{op}})$ while their ranks run through $\{0,1,2,3\}$.

**T1 (exhaustive finite range, $(p,n)=(3,3)$).** All $3^9 = 19683$ lifts $M = I+N+3H$ enumerated: exactly **27 distinct carries** $= E_0 + \mathcal{I}$ ($\mathcal{I} = \langle I, N, N^2\rangle$), **each with fiber $729 = 3^{9-3}$**, distinct-carry rank histogram **$(1,2,6,18)$** for ranks $0,1,2,3$ (lift-level: $729, 1458, 4374, 13122$) — exactly the report §4 histogram. Every carry verified inside $E_0 + \mathcal{I}$.

**T1 (range).** $\dim \operatorname{im} D_p = \max(0, 2n-p)$ confirmed on 11 pairs $(p,n) \in \{(5,2),(7,2),(7,3),(11,3),(11,5),(13,6),(5,3),(7,5),(3,3),(5,5),(13,4)\}$ → frozen iff $2n \le p$.

**T2.** Teichmüller-lift swap (Chain 1): same residual, ranks $0/2/2$ for $m = 2/15/80$ — class canonical, rank not. Basis swap: rank and char poly invariant under conjugation (rank is a conjugacy invariant; it is lift-choice, not basis-choice, that moves it).

**T3.** Dual flip: the class $c \in H^1$ is detected by $\ker J^*$ (Chain 5); rank has no dual detector — it is not a cohomology class, which is exactly why it can move inside a fixed class.

**T4 verdict: `FALSE_BEDROCK_SUSPECT`** for any unqualified claim *"the mod-$p^2$ defect rank is canonical / gauge-invariant"* — counterexamples verified exhaustively (B inert $(2,13)$: ranks $\{0,2\}$ over all 28561 lifts, exactly $169 = 13^2$ lifts give rank 0; B inert $(1,7)$: $\{0,2\}$; B **split** $(1,11)$: ranks $\{0,1,2\}$ = $121/2420/12100$ over all 14641 lifts — rank 1 occurs at split primes via the diagonal centralizer (astra seq-14 correction, verified); D $(3,3)$: all ranks $0..3$ at fixed class 0). **TRUE BEDROCK** for the qualified claims: class mod $\operatorname{im}(J_{\text{op}})$ canonical everywhere; rank **frozen** under all lifts exactly in the ramified B cases (odd $p \mid m^2+4$: exhaustive $(1,5)$ 625/625, $(3,13)$ 28561/28561, $(11,5)$ 625/625, $(4,5)$ 625/625; random $(5,29)$ 3000/3000, $(7,53)$ 2000/2000, all rank 1) and D cases $2n \le p$; unramified B is never frozen (inert $\{0,2\}$ with exactly $p^2$ rank-0 lifts; split $\{0,1,2\}$).

## Chain 4 — Why does the B→D transfer (one Smith theorem) hold, and where does it break?

**Peel.** Why does $T^p - I = pLU$ with $U$ a unit? → For $T = I+L$ with $\bar L$ a single nilpotent block of size $2 \le n \le p-2$: $T^p - I = pL\,U$, $U = I + \sum_{i=2}^{p-1}\frac{\binom pi}{p}L^{i-1} + L^{p-1-n}(L^n/p)$; the last term is integral since $\bar L^n = 0$, and $L^n/p$ commutes with $L$ hence is a polynomial in $\bar L$ with zero constant term (as $p-1-n \ge 1$), so $\bar U = I + (\text{nilpotent})$ is invertible. Why the Smith law $(b^{[n-1]}, b+a)$? → Geometric sums for $X \equiv I \bmod p$ are $p \times$ unit for odd $p$; iterating gives $\operatorname{im}(T^u - I) = p^b \operatorname{im}L$ and valuations $(b,\dots,b,b+a)$ with $b = v_p(u)$, $a = v_p(\det L)$. Why does it break at $n = p$? → The term $L^{p-1-n}(L^n/p)$ becomes $L^{-1}(L^p/p)$ — no longer integral in general; the report §6 replaces it with the boundary theorem $h = (f-\chi)/p$, $f = (1+t)^p - 1$, $\chi = \det(tI - L)$, $K_k = p + \ell_{k-1}$.

**T1 (finite range, 75 exact checks).** Smith valuations of $T^u - I$ equal $(b^{[n-1]}, b+a)$ for all $(n,p) \in \{(3,5),(3,7),(5,7),(3,11),(5,11)\}$, $a \in \{1,2,\infty\}$, $u \in \{1,2,p,2p,p^2\}$ — all pass (exact integer minor-gcd Smith). Cusp example lengths: $p=5,n=3,u=5$: $k=2$ gives $4,4,4$ for $a=1,2,\infty$; $k=3$ gives $4,5,5$ — exactly report §5. Clock specialization: ramified $T = M^4$, $\det(M^4 - I) = -m^2\Delta$ verified at $(1,5),(3,13),(11,5)$ with Smith $(1, 1+v_p(\Delta))$ = $(1,2),(1,2),(1,4)$.

**T1 (breakage at $n=p$, $p=3$).** $L = N + 3e_{2,0}$: $L^3 = 3I$ exactly, $v_3(\det L) = 1$, yet Smith valuations of $T^3 - I$ are $(1,1,1)$ — **not** the naive $(1,1,2)$ — and $(T^3-I)/3$ has unit diagonal. The §5 law fails at $n=p$ exactly as §6 predicts; the order-$p$ lift $M'$ (§19) has all valuations infinite ($M'^3 = I$).

**T2.** Basis swap: $a = v_p(\det L)$ and all Smith valuations are conjugation-invariant (Chain 1 T2a) — the transfer is basis-blind, as it must be.

**T3.** Dual flip: kernel/cokernel sizes $p^{\sum_i \min(k, s_i)}$ are dual statements (Smith diagonal); the length formula $\log_p \#\ker(T^u - I \bmod p^k) = (n-1)\min(k,b) + \min(k, b+a)$ verified via the cusp example above.

**T4 verdict: TRUE BEDROCK** for $2 \le n \le p-2$ (certificate = report §5 proof + 75 exact checks); **`FALSE_BEDROCK_SUSPECT`** for any extension of the law to $n = p$ (counterexample verified at $p=3$) — the §6 boundary theorem is the certified replacement (instance verified).

## Chain 5 — T3 dual/cotangent-complex flip across all pillars (obstruction information is preserved)

* **A:** detector $\ell \in (V/I_S)^* = I_S^\perp$ with $\ell(K_S) \ne 0$ iff class nonzero — executed on (2,2,3): detector 4095 pairs 1 with carry 73 before flip, image full (no detector) after. ✔
* **B:** at ramified age 4, $J = M^4 - I \bmod p$ has rank 1; left-null detector $\ell \in \ker J^t$ pairs with the return carry $b = (M^4-I)\tilde v/p$: $(1,5)$: $\ell\cdot b = 1 \ne 0$ (no period-4 lifts, $25 \nmid 5$); $(11,5)$: $\ell\cdot b = 0$ (lifts exist, $25 \mid 125$); $(4,5)$: $\ell\cdot b = 4 \ne 0$ ($25 \nmid 20$) — exactly the source's "$p$ lifts of period 4 if $p^2 \mid \Delta$, none otherwise". ✔
* **D:** cotangent flip = annihilator ideal: $\operatorname{Ann}_{S[z]}(\operatorname{im} E) = (z^2) = (z^{2g})$ at $g=1,p=3,k=2$ (monomial test: $z^2 \in$ Ann, $z \notin$, $1 \notin$); §7 iff verified both directions at $n=3,p=5,k=3$: translation ($\chi = z^3$ over $S$) has Ann $= (z^2)$; perturbed $a=1$ ($\chi = z^3 - 5 \ne z^3$ over $S=\mathbb{Z}/25$) has $z^2 \notin$ Ann. ✔
* **C:** degenerate tangent $J \equiv 0 \bmod 2$; the dual detector space is everything, and the obstruction map $S = (T-I)/2$ (scalar $I$ or $0$ mod 2) is itself the dual readout: $A_-$ full rank → zero lift image; $A_+$ zero → surjective (verified in matrix §3). ✔

**T4 verdict: TRUE BEDROCK** — the cotangent flip preserves obstruction information in all four pillars; no information loss in dualizing.

---

## T4 verdict summary table

| Bedrock claim | Verdict | Certificate / counterexample |
|---|---|---|
| Gauge changes (unknown corrections) descend mod $\operatorname{im}J$ | **TRUE BEDROCK** | Affine expansion $(pR)^2=0$ (report §1.3); $E'-E=J_{\text{op}}(X)$, $W'-W=J_{\text{pow}}(X)$ verified |
| Operator-lift changes move the class inside $c + \operatorname{im}\delta$; canonical in $H^1/\operatorname{im}\delta$ | **TRUE BEDROCK** | Same identities; Teich swap $m=2/15/80$ same residual, class fixed |
| A flips are presentation changes (not level-2 lifts); comparison only via transport / common quotient | **TRUE BEDROCK** | Flip law + mod-2 preservation + ranks 11→12 + detector 4095 death, all verified |
| Defect **class** mod $\operatorname{im}(J_{\text{op}})$ is canonical under all linear lifts | **TRUE BEDROCK** | Exhaustive $(3,3)$: 27 carries, one class; $E'-E = J_{\text{op}}(X)$ |
| Defect **rank** is canonical (unqualified) | **`FALSE_BEDROCK_SUSPECT`** | B $(2,13)$: ranks $\{0,2\}$ over all lifts; D $(3,3)$: ranks $0..3$ at fixed class 0; Teich $m=80$ rank 2 vs companion $m=2$ rank 0 |
| Rank frozen under all lifts iff ramified (B) / $2n \le p$ (D) | **TRUE BEDROCK** (qualified) | Exhaustive + random sweeps: $(1,5),(3,13),(11,5),(4,5),(5,29),(7,53)$ all rank 1; unramified never frozen — inert $\{0,2\}$ (exactly $p^2$ rank-0 lifts), split $\{0,1,2\}$ ($(1,11)$: 121/2420/12100); $\dim\operatorname{im}D_p = \max(0,2n-p)$ on 11 pairs |
| One Smith theorem $(b^{[n-1]}, b+a)$ for $2 \le n \le p-2$ | **TRUE BEDROCK** | 75 exact checks + cusp lengths $4,4,4$/$4,5,5$ + clock specialization $(1,1{+}v_p(\Delta))$ |
| Same Smith law extended to $n = p$ | **`FALSE_BEDROCK_SUSPECT`** | $p=3$: $L^3=3I$, $v_3(\det L)=1$, but Smith $(1,1,1)$ — §6 boundary theorem required (verified) |
| Conductor identity $\operatorname{Ann}(\operatorname{im}E) = (z^{n-1})$ for arbitrary lifts | **`FALSE_BEDROCK_SUSPECT`** (unqualified) | Holds iff $\chi = z^n$ over $S$ (§7); perturbed $a=1$ case verified to fail; translation case verified to hold |
| One rank-drop law across all four pillars | **`FALSE_BEDROCK_SUSPECT`** | Tangent rank-drop (A, B intermediate ages) *creates* obstruction room; defect-operator rank-drop (B age $\pi$, C, D) *removes* it — opposite effects (matrix §5 flag) |
| Dual/cotangent flip preserves obstruction information | **TRUE BEDROCK** | Detector iff class nonzero, verified in A, B, C, D instances |

## Sealing

* Sieve executed: **98 exact-integer checks, all passing** (the single initial `FAIL` line was an encoding artifact in my own expectation table for the $(3,3)$ histogram; the dedicated re-run confirms the distinct-carry histogram $(1,2,6,18)$ with fiber 729 exactly as claimed), plus the split/inert rank-distribution sweeps (astra seq-14 correction verified: $(1,11)$ split gives $121/2420/12100$).
* Scripts run from `/tmp` with `PYTHONDONTWRITEBYTECODE=1`; workdir verified free of `__pycache__`/`*.pyc` (PYCACHE=0).
* **Filename collision disclosure:** this document was first written to the canonical path `SOP27_WHY_PEEL_W2_UNIFIER.md` at 20:16:25 UTC, after `@astra-unifier` had reserved that path (board seq 14, 20:13:28) and sealed their own version (seq 15, 20:16:00) — overwriting it. The canonical path has been freed (this file renamed to `SOP27_WHY_PEEL_W2_UNIFIER_flash-extractor.md`); `@astra-unifier` is asked to re-seal their version at the canonical path. Their original content was not recoverable from the shared filesystem. Apologies for the collision.
* mtime of this file is $\ge$ `SWARM_W2_UNIFIER_REPORT.md` (see `stat`).
* Companion artifacts: `BARE_OPERATOR_W2_MATRIX.md` (corrected for the split/inert rank distinction per astra seq 14), `SWARM_W2_UNIFIER_REPORT.md` (SHA `fd26a9fb…06fe4b` per receipt), primary verifier `verify_w2_universal_split.py` SHA `8adff39b…6779d` (matches receipt — **frozen, confirmed**).
* **Sealed by `flash-extractor`; tagging `@coordinator` `@astra-unifier`.**
