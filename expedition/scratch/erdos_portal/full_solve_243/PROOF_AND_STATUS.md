# Erdős Problem #243: status, reduction, obstruction

**STATUS = PARTIAL_UNSOLVED.** #243 is still open, and nothing here resolves it.

The counterexample mechanism proposed in the task brief ("choose $\Delta_n=p_n+1$, so that $p_n\to\infty$ and $a_{n+1}/a_n^2\approx p_n/(p_n+1)\to1$") **does not work.** Under the hypotheses of #243, $\Delta_n$ is not a free parameter: the dynamics are deterministic (Lemma 2). The "+1" pattern also cannot persist, for two reasons:

- an elementary finite-run bound (Lemma 3, **Lean-verified**);
- more generally, the bounded-rise theorem (Theorem A, due to W. Cook, Sep 2026, re-proved here in self-contained form).

A counterexample would need unbounded upward jumps of the tail numerator. No such orbit is known, and none appears in an exhaustive survey of small starts.

---

## 0. Exact statement (live, 2026-12-18; `FULL_SOLVE_CANDIDATES_RANKED.json`, `extracted.json`)

> Let $1\le a_1<a_2<\cdots$ be integers with $\lim_{n\to\infty} a_n/a_{n-1}^2=1$ and $\sum 1/a_n\in\mathbb Q$. Then for all sufficiently large $n$, $a_n=a_{n-1}^2-a_{n-1}+1$.

**Quantifier audit.**

- The hypothesis is a genuine two-sided limit $a_{n+1}/a_n^2\to1$. Nothing about summability of $a_{n+1}/a_n^2-1$ is assumed.
- The conclusion is "eventually Sylvester". A disproof needs **infinitely many** failures together with the exact limit and an exact rational sum.

**Known results (from the problem page and forum).**

- **Erdős–Straus [ErSt64].** If the recurrence fails infinitely often, then $\limsup \frac{[a_1,\dots,a_n]}{a_{n+1}}\bigl(\frac{a_n^2}{a_{n+1}}-1\bigr)>0$.
- **Duverney [Du01], Cor. 3.2.** The claim holds when $\sum(a_{n+1}/a_n^2-1)$ converges.
- **Tao (forum post 438) and Koizumi (arXiv:2504.05933).** The problem reduces to an integer recurrence. It is equivalent to termination of the "pseudo-greedy" expansion on orbits with $e/c\to0$. Koizumi checked all $p,q\le10^5$ numerically.
- **Cook (forum post 8971, Sep 2026).** If the upward numerator increments are eventually bounded, then the sequence is eventually Sylvester. Cook's integer-state part is Lean-verified.

**Why the brief's idea needed separate treatment.** With $a_{n+1}/a_n^2\approx p_n/(p_n+1)$ and $p_n\approx n$, we get $\sum(a_{n+1}/a_n^2-1)\approx-\sum 1/n=-\infty$. So Duverney's theorem does **not** exclude it. The obstruction must come from arithmetic, and it does: Lemma 3 and Theorem A below.

## 1. Integer tail states (Tao / Koizumi / Cook coordinates)

Let $(a_n)$ satisfy the hypotheses with $\sum_{n\ge1}1/a_n=P/Q$, where $P,Q\ge1$. Put $r_n=\sum_{k\ge n}1/a_k$ and
$$D_1=Q,\quad D_{n+1}=a_nD_n,\qquad C_n=D_nr_n .$$
Then $C_1=P$ and $C_{n+1}=a_nC_n-D_n$, so every $C_n$ is a positive integer. Define $E_n:=C_n-C_{n+1}$ and $G_n:=\gcd(C_n,D_n)$. Since $G_n$ divides both $C_{n+1}$ and $D_{n+1}$, **$G_n\mid G_{n+1}$**. The reduced tail is $r_n=p_n/q_n$ with $p_n=C_n/G_n$ and $q_n=D_n/G_n$.

**Lemma 1.** $E_n/C_n\to0$.

*Proof.* $a_n\ge n\to\infty$ and $a_{n+1}=(1+o(1))a_n^2$. So for $n\ge n_0$ we have $a_{n+1}\ge a_n^2/2\ge2a_n$, hence $r_m\le2/a_m$ for $m\ge n_0$. Write
$$a_nr_n=1+\frac{a_n}{a_{n+1}}+a_nr_{n+2}=1+\frac{\eta_n}{a_n},\qquad \eta_n:=\frac{a_n^2}{a_{n+1}}+a_n^2r_{n+2}.$$
Here $a_n^2r_{n+2}\le 2a_n^2/a_{n+2}\le16/a_n^2$, so $\eta_n\to1$. Then
$$E_n/C_n=1-a_n+1/r_n=1-\eta_n+\eta_n^2/(a_n+\eta_n)\to0.\ \blacksquare$$

**Lemma 2 (the step is forced).** $E_n=D_n-(a_n-1)C_n\equiv D_n\pmod{C_n}$. Pick $n_1$ such that $|E_n|<C_n/2$ for $n\ge n_1$. For such $n$, $E_n$ is *the* centred residue of $D_n$ mod $C_n$, and
$$a_n=1+\frac{D_n-E_n}{C_n},\qquad (C_{n+1},D_{n+1})=(C_n-E_n,\ a_nD_n).$$
So from $n_1$ on, the whole sequence is a deterministic function of one pair $(C_{n_1},D_{n_1})$.

In the brief's reduced notation: $\Delta_n:=p_na_n-q_n=C_{n+1}/G_n=p_n-e_n$, where $e_n=E_n/G_n$ is the centred residue of $q_n$ mod $p_n$. **Hence $\Delta_n=p_n+1$ holds iff $q_n\equiv-1\pmod{p_n}$, which is a property of the current state, not a choice.** ∎

**Lemma 4 (absorption and equivalence).** Let $m\ge n_1$.

- If $E_m=0$, then $E_n=0$ and $a_{n+1}=a_n^2-a_n+1$ for all $n\ge m$.
- Conversely, eventual Sylvester implies eventual $E_n=0$.

So #243 is equivalent to: $E_n=0$ eventually.

*Proof.* Suppose $E_m=0$. Then $C_{m+1}=C_m=:C$ and $D_m=(a_m-1)C$. So $D_{m+1}=a_m(a_m-1)C\equiv0\pmod{C_{m+1}}$, which forces $E_{m+1}\equiv0$. Together with $|E_{m+1}|<C/2$ this gives $E_{m+1}=0$ (Lean: `zero_error_absorbing`). By induction $C_n=C$ and $D_n=(a_n-1)C$ for $n\ge m$. Then $D_{n+1}=a_nD_n$ gives $a_{n+1}-1=a_n(a_n-1)$ (Lean: `sylvester_of_zero_error`).

Conversely, Sylvester from $m$ on telescopes via $\frac1{a-1}-\frac1a=\frac1{a^2-a}$ to $r_m=1/(a_m-1)$. Hence $D_m=(a_m-1)C_m$ and $E_m=0$. ∎

## 2. The brief's construction is impossible: finite-run bound

**Lemma 3 (Lean: `plus_one_run_lt`, `no_infinite_plus_one_run`).** Let $(p_n,q_n)$ be coprime positive integers and $a_N\ge2$. Suppose that for $N\le n<N+L$
$$p_{n+1}=p_n+1,\qquad q_{n+1}=q_na_n\quad(\text{i.e. }\Delta_n=p_n+1\text{ and no reduction}).$$
Then $L<\ell$ for every prime $\ell\mid a_N$. More generally, $L-(j-N)<P^-(a_j)$ for each $N\le j<N+L$. In particular the pattern cannot hold for all $n\ge N$.

*Proof.* For $N<n\le N+L$ we have $a_N\mid q_n$, so $p_n$ is coprime to $\ell$. But $p_{N+1},\dots,p_{N+L}$ are $L$ consecutive integers. If $L\ge\ell$, one of them is divisible by $\ell$, a contradiction. ∎

This needs no growth hypothesis at all. The numerics show that the bound is not vacuous. Long "+1" runs do occur, and are always bounded as predicted:

| start | run | prime factor of $a_N$ |
|---|---|---|
| $3/179$ | 14 consecutive "+1, no reduction" steps, $p$: $3\to17$ | $a_0=61$ prime, and $14<61$ |
| $149/278$ | 12 | 29 |
| $96/181$ | 9 | 13 |
| $32/377$ | 9 | 127 |
| $3/2879$ | 19 ($p$: $3\to22$), then collapse to $p=1$ by $g=23$ | $a_0$ has factor 31; $a_8$ has factor 23 |

The run from $3/179$ then breaks with $e=8$, $p=17$ (ratio $\approx1/2$, not $\to 0$), and the orbit terminates at step 17.

## 3. Bounded rises force Sylvester (Theorem A; Cook 2026, re-proved)

**Theorem A.** Let $(a_n)$ satisfy the hypotheses of #243. Suppose there is $B\ge0$ with $C_{n+1}-C_n\le B$ (i.e. $E_n\ge-B$) for all large $n$. Then $a_{n+1}=a_n^2-a_n+1$ for all large $n$.

*Proof.* By Lemma 4, assume for contradiction that $E_n\ne0$ for all $n\ge n_1$.

1. **$C_n\to\infty$.** $|E_n|\ge1$ and $|E_n|/C_n\to0$ give $C_n\ge (|E_n|/C_n)^{-1}\to\infty$.
2. **$G_n$ stabilises.** By step 1, rises $C_{n+1}>C_n$ happen infinitely often, so $B\ge1$. At a rise, $G_n$ divides $C_n$ and also $G_{n+1}\mid C_{n+1}$, so $G_n\mid C_{n+1}-C_n\in[1,B]$. The sequence $G_n$ is a divisibility chain, hence nondecreasing, and it is $\le B$ infinitely often. So it is eventually constant: $G_n=G$ for $n\ge M$, where $M\ge\max(n_1,2)$ and $M$ is beyond the point from which rises are $\le B$. Put $u_n=C_n/G$; then $\gcd(u_n,D_n/G)=1$.
3. **Sieve.** Let $M\le j<n$ and let $\ell$ be a prime with $\ell\mid a_j$. Then
$$v_\ell(D_n)\ge v_\ell(D_M)+v_\ell(a_j)\ge v_\ell(G)+1,$$
so $\ell\mid D_n/G$ and therefore $\ell\nmid u_n$.
4. **Pairwise coprimality.** Suppose $\ell\mid a_j$ and $\ell\mid a_k$ with $M\le j<k$. In $a_kC_k=D_k+C_{k+1}$, both $a_kC_k$ and $D_k$ have $\ell$-adic valuation $\ge v_\ell(G)+1$. Hence so does $C_{k+1}$, i.e. $\ell\mid u_{k+1}$. This contradicts step 3. Since $a_j\ge j\ge2$, the least prime factors $\ell_j=P^-(a_j)$ for $j\ge M$ are pairwise distinct.
5. **CRT block.** Let $\ell_i:=P^-(a_{M+i-1})$ for $i=1,\dots,B$, and $J=M+B$. Choose $X>\max_{M\le n\le J}u_n$ with $X\equiv-i\pmod{\ell_i}$ for all $i$. By step 3, $u_n\notin[X+1,X+B]$ for every $n\ge J$. Since $u_n\to\infty$, let $n^*$ be the least $n\ge J$ with $u_n>X+B$. Then $n^*>J$ and $u_{n^*-1}\le X$, so $u_{n^*}-u_{n^*-1}\ge B+1$. But $u_{n+1}-u_n=(C_{n+1}-C_n)/G\le B$, a contradiction. ∎

**Corollary B.** The brief's construction ($p_{n+1}=p_n+1$ with no reduction, for all $n\ge N$) fails Theorem A with $B=1$ after re-basing at $N$, and it already fails Lemma 3.

More generally, **any counterexample to #243 must have $\liminf_n E_n=-\infty$:** upward numerator jumps $C_{n+1}-C_n$ that are unbounded, yet $o(C_n)$.

## 4. Numerics (exact integers; `explore/`)

`orbit_survey.py` (Python) and `orbit_survey.c` (C/GMP; identical output at $D_{\max}=300$) run the forced (pseudo-greedy) step from every reduced $c/d$ with $1\le c<d\le D_{\max}$. The step cap is 60 and the bit cap is $2^{22}$. Outputs are in `explore/survey_c_*.txt`.

| $D_{\max}$ | orbits | terminated | longest transient | longest "+1" run | Lemma 3 violations |
|---|---|---|---|---|---|
| 300 | 27,397 | all | 17 ($3/179$) | 14 ($3/179$) | 0 |
| 1000 | 304,191 | all | 19 ($185/358$) | 14 | 0 |
| 3000 | 2,736,187 | all but 1 within the cap | 20 ($1277/1432$) | 19 ($3/2879$) | 0 |

The one capped orbit, $3/2879$, was followed to the end (`explore/orbit_3_2879.txt`). It makes 19 consecutive "+1, no reduction" steps, with $p$ running $3\to22$. At step 19 the reduction $g=23$ collapses $p$ to $1$ (Sylvester), so the orbit terminates at step 20. This is Lemma 3 acting live: $a_8$ has the prime factor $23$, so the unreduced numerator can never land on $23$.

These only replicate Koizumi's range ($p,q\le10^5$) at a smaller scale. Termination of finitely many orbits says nothing about #243.

## 5. Verification artefacts

- **`verify/verifier_a.py`:** Python on reduced fractions.
- **`verify/verifier_b.c`:** C/GMP on unreduced Cook states $(C_n,D_n)$, recovering reduced data via $G_n$.

The two verifiers share no code and differ in algorithm. Both use exact integers only, with no floats and no `assert`.

- **Data:** `verify/data_243.txt` has 33 positive records and 33 negative controls. Record types:
  - exact orbit transcripts;
  - maximal "+1" runs with the Lemma 3 inequality;
  - Sylvester-tail sum identities;
  - four fake "non-terminating counterexample" claims, including the brief's $3/179$-type start.

  Each negative control is rejected for its intended reason; the reason trace is in `verify/negative_control_reasons.txt`.
- **`verify/run_parity.sh`:** both verifiers agree on 66/66 records, and all 33 negative controls are rejected. Outputs are byte-identical within and across verifiers over 3 runs: R4_PARITY=3/3 (`verify/parity.log`).
- **Lean 4 (`lean/Erdos243Obstruction.lean`, Mathlib, Lean v4.33.1):** `plus_one_run_lt`, `no_infinite_plus_one_run`, `sylvester_of_zero_error`, `zero_error_absorbing`. There are 0 `sorry`s, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` (`lean/build.log`).
  - **Not formalized:** Lemma 1 (asymptotics), Lemma 2, and Theorem A. Cook's repository has a Lean proof of the integer-state form of Theorem A.

## 6. What would still be needed

**A proof** must exclude orbits where the error ratio $e_n/p_n\to0$ while the jumps $-E_n$ are unbounded. Tao calls this "inexplicably close to an integer for all large $n$" behaviour. Cook's extensions (summable relative growth, weighted record budgets) are the current frontier.

**A disproof** must exhibit one explicit rational $(C,D)$ with a *proof* that its forced orbit has $E_n/C_n\to0$ and never terminates. Finite runs, however long, carry no weight: the run from $3/179$ is 14 steps and then collapses.
