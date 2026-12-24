# Ping-Pong 1 · Round 3 (Model A) — synthesis, formalisation, staged PR

Date: 2026-12-19.
* **Staged:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c`, branch `feat/pp1-erdos-700c-binomial-gcd`, commit `536392b`, author Ahraz Arifuddin.
* **Not pushed. No PR opened.**

## 0. Bottom line (honest)

**Erdős 700(c) is not settled.** No exponent beyond $A=1$ is proved, and neither round produced a route that closes the simultaneous-absence step (R1's Step 3 / B1).

What this round delivers is narrower:
* a fully formal proof of every structural lemma an attack needs, including the Round 2 unlock in generalised form;
* a correct statement of the Erdős–Szekeres bound, together with its prime-power caveat;
* one new exact data point, the least six-prime hit $275730$, checked exhaustively by an integer-only verifier.

## 1. Adjudication of Round 2 (B)

| R2 item | Verdict | Effect on Round 3 |
|---|---|---|
| §2a: $f(n)\le n/Q(n)$ fails for prime powers | **Accepted (edge case).** For $n=p^a$ the index $Q=n$ is outside $1<k\le n/2$. | The bound is now stated and proved formally only for non-prime-powers: `exists_index_unitary` needs cofactor $m\ge2$. |
| §2b: "$Q(n)\ge(1-o(1))\log n$ is false" | **Rejected.** This is a *lower* bound, so a large $Q$ satisfies it. Proof: $\log n=\sum a_p\log p\le\pi(Q)\log Q=(1+o(1))Q$ by PNT, since every $p^{a_p}\le Q$ and every $p\le Q$. | No change. The $A=1$ case stands for non-prime-powers. |
| §2c: L3 hole at prime powers | **Accepted, fixed.** $f(p^a)=p$ gives $n/f=p^{a-1}\ge\sqrt n$, which is far beyond any $(\log n)^A$. | Recorded in the README. |
| §3: B3 rate is ~90%, not ~1/6 | **Partly accepted.** R1's 1/6 was the success rate of the *single* witness $k=pq$. R2 measured co-dominability over *all* $t$. These are different quantities and both are plausible. R2 is right that the useful per-pair rate is high. | The real gap is unchanged: joint success over many pairs (independence). No almost-all theorem is claimed. |
| §5a: Lemma R1/R2 (absent prime ⇒ $p\mid k$; recursive reduction) | **Accepted. This is the main unlock.** Generalised to prime powers: if $p^a\mid n$ and $p\nmid\binom nk$ then $p^a\mid k$. Proved in one line from $n/\gcd(n,k)\mid\binom nk$, with no digit argument. | Formalised as `pow_dvd_of_not_dvd_choose`. Combined with R1's L1, it becomes `saving_dvd_gcd`: the saving *divides* $\gcd(n,k)$, which strengthens R1's "≤". |
| §5b: $B(S)>0$ ⇒ co-dominable (0 false positives) | **Not adopted.** An expected count of at least 1 does not imply existence. Zero false positives on 2442 pairs mostly reflects that $B(S)>0$ is rare. No proof is attempted. | Listed as open in §4. |
| §4: $(\log\log n)^2$ law survives | Agreed. The minimum ratio is 0.549, at $n=147407$, and nothing contradicts the conjecture. | Not part of the PR, because it is heuristic. |

**Side observation made while building the negative control.**
* For $p^b\mid n$ with $b<a$, the identity $\gcd(n,\binom n{p^b})=n/p^b$ also held for every $n<200$. By Kummer, $v_p\binom n{p^b}=a-b$, so the kicker works for *every* prime-power divisor, not only the unitary one.
* It fails only at composite indices. The first failure is $(n,q)=(30,6)$, which is the control used in the PR.

## 2. Formal proofs — `BinomialGcd.lean` (Lean 4.36.0 + Mathlib)

Mathlib is used for `Choose.choose_modEq_choose_mod_mul_choose_div_nat` (Lucas). There are no `sorry`, no `native_decide`, no `partial` and no custom axioms. Every public theorem was checked with `#print axioms`:

| theorem | axioms |
|---|---|
| `div_gcd_dvd_choose`, `div_gcd_dvd_gcd_choose`, `saving_dvd_gcd` | propext, Quot.sound |
| `pow_dvd_of_not_dvd_choose`, `choose_pow_mul_modEq`, `gcd_choose_unitary`, `exists_index_unitary`, `saving_of_absent_pair` | propext, Classical.choice, Quot.sound |

Checks run:
* `lean -DwarningAsError=true` exits 0.
* `leanchecker -v BinomialGcd` exits 0 (`work/r3_leanchecker.log`).
* `leanchecker --fresh BinomialGcd` was started on the Mathlib closure (`work/r3_fresh.log`). **Its result was not available when this report was written; see §5.**
* A pure-`Init` build was not attempted, because Lucas is needed and Mathlib supplies it. The prompt allows Mathlib when it is needed.

Key new proof: `choose_pow_mul_modEq`, i.e. $\binom{p^{a}m}{p^{a}}\equiv m\pmod p$. It is an induction on $a$ that peels one zero digit per step with Lucas. Combined with $m\mid\binom{p^am}{p^a}$, coprimality then gives `gcd_choose_unitary`.

## 3. Exact verifier — `verify_binomial_gcd.py`

* Integers only, using `math.comb`, `gcd` and `isqrt`.
* An AST audit found **0 float literals and 0 `Assert` nodes**.
* Ten checks, positive and negative, all PASS.
* The three runs `-I -B`, `-I -O -B` and `-I -B -W error` gave byte-identical stdout, with sha256 `651ceb40…966a69`.
* The verifier checks:
  * the unitary identity on 3013 cases;
  * two negative controls: the composite index $(30,6)$, and prime powers excluded from range;
  * `saving_dvd_gcd` and the absent-prime-power lemma on 80199 pairs;
  * Legendre valuations against exact binomials;
  * $f(4r)=4$ for 76 primes;
  * **the least six-prime hit is 275730**, over all 147 six-prime products up to 275730;
  * $f(275730)=2730$ by a full scan of all $k$;
  * the control that 30030 is not a hit, with witness $k=14$.

## 4. What remains open (for Round 4 / B)

1. **Simultaneous absence (the 700(c) core).** In the critical range $Q(n)<(\log n)^A$, find about $2A$ primes $p\parallel n$ and one $t$ such that $t\prod_{q\ne p}q\preccurlyeq_p n/p$ for all of them. The R2 reformulation and `pow_dvd_of_not_dvd_choose` make this exact. No unconditional construction is known.
2. **Certify the "no six-prime hit with $P\le97$" claim.** It rests on R1's search and is *not* in the PR. A kernel certificate in the style of the earlier `Five.lean` would need about $1.8\times10^5$ witness triples, which is heavy but feasible offline.
3. **Prove or refute $B(S)>0\Rightarrow$ co-dominable.**
4. **Fallback to #364** if B judges 1 hopeless.

## 5. Status of checks at hand-off

| check | result |
|---|---|
| lean, warnings as errors | rc 0 |
| `#print axioms` on 8 public theorems | standard axioms only |
| `leanchecker -v` | rc 0 |
| `leanchecker --fresh` | still running at hand-off (`work/r3_fresh.log`), because the full Mathlib closure is slow. Re-run `verify.sh` before pushing. |
| Python, 3 modes | byte-identical, 0 failures |
| staged files | 6; no personal paths, model names, `.olean` or `__pycache__` (grep-checked) |

## 6. Novelty (Law 4)

* **Classical:**
  * $f\le n/P$ and $f\le n/Q$ (Erdős–Szekeres 1978);
  * $n/\gcd(n,k)\mid\binom nk$;
  * Lucas and Kummer;
  * $f(4r)=4$, which is within the reach of Onishi's results.
* **From R2:** the absent-prime divisibility idea, in its squarefree form.
* **New here, as far as known:**
  * the six-prime minimum $275730$;
  * the divisibility form `saving_dvd_gcd`;
  * the prime-power generalisation of R2's lemma;
  * the formal proofs;
  * the remark that every prime-power divisor index is a kicker.
* **Not claimed:** any progress on the exponent in 700(c).

## Files

* `work/BinomialGcd.lean`, `work/verify_binomial_gcd.py`, `work/v_{a,b,c}.out`
* `work/r3_lean.log`, `work/r3_leanchecker.log`, `work/r3_fresh.log`
* `PR_BODY.md`, `HEADLINER_ENTRY.json`
