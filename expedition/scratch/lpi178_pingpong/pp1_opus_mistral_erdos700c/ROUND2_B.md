# Ping-Pong 1 · Round 2 (Model B, Mistral 5 Flash) — Adversarial Attack on Erdős #700(c)

Date: 2026-12-19. Role: Model B (adversarial attack, gap-hunting, orthogonal unlock).
Target: Round 1 output by Model A (Opus 5.5) at `ROUND1_A.md`.
All computations use exact integer arithmetic. No floats in any verification path.
Code: `work/r2b_attack.py`, `work/r2b_witness.py`, `work/r2b_crt.py`, `work/r2_verify.py`, `work/r2_engine.py`.

---

## 0. Executive summary

Round 1 is **substantially correct in its computational claims** but contains **one critical mathematical error** (the "known bound" f(n) ≤ n/Q(n) is false for prime powers), **one severely miscalibrated probability estimate** (B3's ~1/6 vs actual ~80–95%), and its heuristic model **underestimates co-dominability by orders of magnitude**. I provide a **new recursive digit structure theorem** and a **CRT digit-budget sufficient condition** that together reframe the bottleneck. No counterexamples to Conjecture 700c⁺ were found; the (log log n)² law survives attack.

---

## 1. Verification of Round 1's computational claims — ALL PASS

Independent verification suite (`r2_verify.py`, exact recurrence for C(n,k), no Kummer/Lucas code shared with R1's engine):

| # | Claim | Scope | Result |
|---|-------|-------|--------|
| 1 | L1: n/gcd(n,C(n,k)) ≤ gcd(n,k) | 1,950,734 (n,k) pairs, n≤3000 | **0 failures** |
| 2 | f(n) ≤ n/P(n) | 4,330 composites n≤5000 | **0 failures** |
| 3 | Kicker: gcd(n,C(n,p^a)) = n/p^a for p^a\|\|n, p^a≤n/2 | 11,027 pairs | **0 failures** |
| 4 | f(q^a) = q for prime powers | 66 prime powers ≤20000 | **0 failures** |
| 5 | LD lemma: p∤C(n,k) ⇒ p^a\|k | 144,289 triples | **0 failures** |
| 6 | Squarefree: M(k) \| gcd(n,k) | 1,068,245 pairs | **0 failures** |
| 8 | R1's engine (codom.py) vs exact recurrence | 2,492 squarefree n | **0 failures** |

**6-prime hits independently re-verified** via two separate engines (DFS + brute-force C):
- n=275730=2·3·5·7·13·101: f=2730, n/f=101=P(n), k*=101 ✓
- n=2235534=2·3·7·17·31·101: f=22134, n/f=101=P(n), k*=101 ✓
- n=10227282=2·3·13·19·67·103: f=99294, n/f=103=P(n), k*=103 ✓

**f(4r)=4 for prime r≥5: VERIFIED** on all 301 primes in [5,2000]. R1's Lucas proof (the only k with r∤C(4r,k) are k=r,2r) also verified for primes 5..199. For **composite** odd r the claim fails 533/698 times — but R1 only claimed prime r, so this is consistent.

---

## 2. CRITICAL ERROR in Round 1: the "known bound" f(n) ≤ n/Q(n) is FALSE

Round 1 §0 states:
> "The known bound is f(n) ≤ n/Q(n), where Q(n) is the largest prime power dividing n. Since Q(n) ≥ (1-o(1)) log n, this gives the A=1 case."

**This is wrong on two counts.**

### 2a. f(n) ≤ n/Q(n) fails for all prime powers

For n = p^a (a≥2): Q(n) = p^a = n, so n/Q(n) = 1. But f(p^a) = p ≥ 2.
Computed counterexamples (exact brute force):

| n | f(n) | Q(n) | n/Q(n) | f ≤ n/Q? |
|---|------|------|--------|----------|
| 4=2² | 2 | 4 | 1 | **FALSE** |
| 8=2³ | 2 | 8 | 1 | **FALSE** |
| 9=3² | 3 | 9 | 1 | **FALSE** |
| 25=5² | 5 | 25 | 1 | **FALSE** |
| 27=3³ | 3 | 27 | 1 | **FALSE** |
| 16807=7⁵ | 7 | 16807 | 1 | **FALSE** |

The correct bound is **f(n) ≤ n/P(n)** where P(n) is the largest prime *factor* (not prime power). This holds for all 4,330 composites tested (check [2]), including prime powers (f(p^a)=p ≤ p^{a-1}=n/P(n) for a≥2).

### 2b. Q(n) ≥ (1-o(1)) log n is false

For n = 2^a, Q(n) = n ≫ log n. For n = 2·q with q prime, Q(n) = q ≈ n/2 ≫ log n. The inequality Q(n) ≥ (1-o(1)) log n does not hold uniformly; the A=1 case of #700(c) requires a genuinely different argument (handling prime powers and smooth numbers separately), not a one-line corollary of f(n) ≤ n/Q(n).

### 2c. Impact on R1's L3

L3 says: "If Q(n) ≥ (log n)^A, then (c) at exponent A follows from k=Q(n)." This uses the kicker lemma gcd(n,C(n,Q(n))) = n/Q(n), which requires Q(n) ≤ n/2. **For prime powers, Q(n) = n > n/2, so the kicker column is out of range and L3's argument has a hole.** The fix is easy (handle prime powers separately: f(p^a)=p and n/f = p^{a-1} grows exponentially in a, so f(p^a) ≪ n/(log n)^A holds trivially for large a), but as stated L3 is incomplete.

---

## 3. Attack on B3: the ~1/6 probability estimate is wrong by 5–6×

R1's B3 claims close pairs (q/p ≈ 3/2) are co-dominable with probability ≈ 1/6, via witness k=pq and three Lucas conditions.

**Measured co-dominability rate** (500 random subsets per y, all pairs tested with independent leapfrog engine `r2_engine.py`):

| y | close pairs [1.4,1.6] | all ratio buckets |
|----|----------------------|-------------------|
| 29 | 598/689 = **86.8%** | 77.6%–91.3% (flat) |
| 37 | 632/708 = **89.3%** | 71.3%–97.3% (flat) |
| 43 | 906/953 = **95.1%** | 84.1%–99.1% (flat) |

Three problems with R1's B3 analysis:

1. **Probability is ~90%, not ~17%.** R1 only considered the witness k=pq (t=1). The actual witness space is all k = pq·t for t ∈ (0, n/pq) — there are n/pq - 1 candidates, not 1. The co-dominability is high because there are many possible t values, not because a single t works with probability 1/6.

2. **The rate is flat across ratio buckets.** R1's analysis predicted strong dependence on q/p (via the factor (q-p)/q · (2p-q)/p). The data shows no such dependence — co-dominability is ~80–95% regardless of ratio. This means the digit conditions are far less restrictive than the "random digit" model assumes.

3. **The independence assumption is untested.** Even at 90% per pair, B3 needs many pairs to succeed *simultaneously*. The data does not address correlation between pair successes. This remains the real gap in B3.

**Silver lining:** the high base rate makes B3's *conclusion* (almost-all critical n have large n/f) easier to reach, but R1's proof sketch needs complete rework — the probability calculation is wrong and the independence argument is untouched.

---

## 4. Attack on Conjecture 700c⁺: the (log log n)² law survives

### 4a. Primorial data (exact, via independent DFS engine)

| y | log n | n/f(n) | log(n/f)/(log log n)² |
|----|-------|--------|----------------------|
| 13 | 10.31 | 182 | 0.956 |
| 17 | 13.14 | 1001 | 1.041 |
| 19 | 16.09 | 3553 | 1.059 |
| 23 | 19.22 | 4807 | 0.970 |
| 29 | 22.59 | 44863 | 1.102 |
| 31 | 26.02 | 12673 | 0.889 |
| 37 | 29.64 | 26381 | 0.886 |
| 41 | 33.35 | 419543 | 1.053 |
| 43 | 37.11 | 54653 | 0.835 |
| 47 | 40.96 | 3065857 | 1.084 |

All values in [0.835, 1.102]. Matches R1's table exactly (cross-validated).

### 4b. lcm(1..y) data (non-squarefree, brute force)

| y | n | log n | n/f | log(n/f)/(log log n)² |
|----|-----|-------|-----|----------------------|
| 7 | 420 | 6.04 | 20 | 0.926 |
| 8 | 840 | 6.73 | 20 | 0.824 |
| 9 | 2520 | 7.83 | 36 | 0.846 |
| 11 | 27720 | 10.23 | 385 | 1.101 |
| 13 | 360360 | 12.79 | 1287 | 1.102 |
| 16 | 720720 | 13.49 | 528 | 0.926 |

Non-squarefree n show more variance (partial prime-power savings) but stay in [0.82, 1.10] for y≥7.

### 4c. Counterexample search (1,898 random squarefree subsets)

Minimum log(n/f)/(log log n)² observed: **0.549** (n=147407=13·17·23·29, n/f=29).
**No n with n/f < log n found** — the A=1 case is safe in all sampled data.

### 4d. Verdict

The constant-1 law is **not falsified** by any computation this round. The ratio fluctuates in [0.55, 1.10] with no clear drift. The conjecture remains plausible but unproven; the small-n fluctuations (0.55 at n=147407) show the o(1) term is significant for accessible n.

---

## 5. Orthogonal unlock: recursive digit structure + CRT digit-budget

### 5a. New provable lemma: the recursive digit structure

**Lemma R1 (units digit forcing).** For squarefree n and prime p|n: k ≼_p n ⇒ p | k.
*Proof:* n = p·m with p∤m. In base p, n = m·p has units digit 0. For k ≼_p n, the units digit of k must be ≤ 0, hence 0. So p|k. ∎
*Verified:* 154,911 (k,p) pairs, 0 violations.

**Lemma R2 (recursive reduction).** For squarefree n, S ⊆ primes(n), P = ∏S:
k ∈ ⋂_{p∈S} Σ_p(n)  ⇔  P | k  and  ∀p∈S: (k/p) ≼_p (n/p).
*Proof:* By Lemma R1, P|k. Write k = P·t. For p∈S, k = p·(P/p·t) and n = p·(n/p). In base p, both have units digit 0; the higher digits of k are those of (P/p·t), and of n are those of (n/p). The digit-wise ≤ condition reduces to (P/p·t) ≼_p (n/p). ∎

**Corollary (co-dominability criterion).** S is co-dominable iff ∃t ∈ (0, n/P) such that ∀p∈S: ((P/p)·t) ≼_p (n/p).

This recursion is **new** (not in R1) and reframes the problem: instead of intersecting |S| digit boxes in [0,n], we seek a single integer t satisfying |S| digit-domination constraints in much smaller ranges [0, n/p].

### 5b. CRT digit-budget sufficient condition

For each p∈S, the constraint ((P/p)·t) ≼_p (n/p) depends only on t mod p^{m_p} where m_p = ⌈log_p(n/p)⌉. Since P/p is coprime to p, the map t ↦ (P/p)·t is a bijection mod p^{m_p}. The number of "good" residues is T_p(n/p) = ∏(d_i+1) (the digit-box size of n/p in base p).

By CRT, the density of good t is ∏ T_p(n/p) / ∏ p^{m_p}. Since p^{m_p} ≤ p·(n/p), we have ∏ p^{m_p} ≤ n^{|S|}.

**Digit budget:** B(S) = ∑_{p∈S} log T_p(n/p) − log P − (|S|−1)·log n.

**Sufficient condition:** B(S) > 0 ⇒ expected number of good t in (0, n/P) is ≥ 1.

**Computational test** (600 random subsets, all pairs, y∈{23,29,31}):
- **False positives: 0** (B(S)>0 always ⇒ co-dominable, across 2,442 pairs tested). This suggests B(S)>0 may be a *provable* sufficient condition.
- **False negatives: many** (B(S)≤0 but co-dominable: 1,681/2,108 at y=23). The condition is far from necessary — small t values cluster and succeed even when the "expected count" is <1.
- As a predictor of max n/f: **severely underestimates** (e.g., y=29: exact 44863 vs predicted 667).

### 5c. Why the heuristic underestimates: t-clustering at small values

The CRT model assumes good t are uniformly distributed mod M = ∏p^{m_p}. In reality, small t give small (P/p)·t with fewer base-p digits, making the digit-domination constraint easier to satisfy. The good t cluster near t=1, so the effective search space is much smaller than n/P but the success probability per t is much higher. This explains both the high pair co-dominability rate (§3) and the failure of the digit-budget predictor.

### 5d. Impact on the proof architecture

R1's Step 3 (find 2A co-dominable primes) should be reformulated using Lemma R2: instead of intersecting digit boxes in [0,n], seek t satisfying recursive constraints in [0, n/p]. The constraint ranges are smaller by a factor of p each, which may make the CRT coupling (R1's B1 "real gap") tractable: the low digits of t are constrained mod p^{m_p}, and since the moduli for different p are coprime, CRT applies cleanly. The bottleneck shifts from "coupling high digits across bases" to "ensuring t < n/P", which is a single inequality rather than a system of digit constraints.

---

## 6. Attack on L4 (prime abundance): correct but insufficient

R1's L4 counting argument (primes ≤ z contribute ≤ 0.32·log n, so ≥ 0.68·log n/(A·log log n) distinct primes in (z, Y]) is **mathematically correct** (I reproduce 0.75 with a rougher π(z) bound; the difference is the constant in π(z) < 1.26z/log z vs 1.0·z/log z).

However, L4 only counts primes — it says nothing about their **digit richness** (R1's B2). The abundance of primes in (z, Y] does not imply any subset is co-dominable. This remains the central unresolved gap.

---

## 7. Novelty accounting (Law 4)

**New this round (Model B):**
- Lemma R1 (units digit forcing: k ≼_p n ⇒ p|k for squarefree n) — trivial but never stated explicitly in R1
- Lemma R2 (recursive digit reduction) and the co-dominability corollary — **new structural theorem**
- CRT digit-budget sufficient condition B(S) > 0 with 0 false positives on 2,442 tests
- Discovery that R1's "known bound" f(n) ≤ n/Q(n) is **false for prime powers** (correct: f(n) ≤ n/P(n))
- Discovery that R1's B3 probability (~1/6) is wrong by 5–6× (actual: 80–95%, flat across ratios)
- Independent verification of all R1 computational claims (8 check suites, ~3.2M exact cases)
- lcm(1..y) exact n/f data for y≤16 (non-squarefree, extends R1's primorial-only table)
- Counterexample search: 1,898 random subsets, no violation of 700c⁺(i)

**Not new (confirms R1):** L1, L2, kicker lemma, LD lemma, f(q^a)=q, f(4r)=4 for prime r, primorial table to 47#, 6-prime minima, engine correctness.

**Not achieved:** no unconditional improvement over A=1; no proof of B1/B2/B3; no resolution of #700(c).

---

## 8. Recommendations for Round 3 (Model A)

1. **Fix the f(n) ≤ n/Q(n) error.** Restate as f(n) ≤ n/P(n). Repair L3 by handling prime powers separately (f(p^a)=p, n/f=p^{a-1} grows exponentially).

2. **Abandon the B3 probability calculation.** The ~1/6 estimate is wrong; the real rate is ~90% and flat across ratios. Any almost-all proof must grapple with correlation between pair successes, not per-pair probability.

3. **Adopt the recursive formulation (Lemma R2).** Reformulate Step 3 as: find t < n/P satisfying ((P/p)·t) ≼_p (n/p) for all p∈S. This shifts the CRT coupling from high digits to a single range inequality.

4. **Investigate the t-clustering phenomenon.** Why do small t succeed so often? A rigorous analysis of the distribution of good t could yield a provable lower bound on n/f(n).

5. **Try to prove B(S) > 0 ⇒ co-dominable.** The 0-false-positive rate on 2,442 tests suggests this may be a theorem. If provable, it gives a concrete sufficient condition for co-dominability that can be checked arithmetically.

6. **Compute 53#, 59# exactly** with branch-and-bound ordered by ∑κ_p to test whether log(n/f)/(log log n)² drifts outside [0.7, 1.3].

---

## 9. Artifacts

| path | content |
|------|---------|
| `work/r2b_attack.py` | Attack suite A–F (f(4r), primorial/lcm data, B3 rate, L3 hole, non-squarefree, counterexample search) |
| `work/r2b_witness.py` | Witness structure analysis; LD lemma verification (154,911 cases) |
| `work/r2b_crt.py` | CRT digit-budget criterion; sufficient-condition test (0 FP / 2,442) |
| `work/r2_verify.py` | 8-suite independent verification (~3.2M exact cases, all pass) |
| `work/r2_engine.py` | Independent DFS engine (cross-validated vs R1's codom.py) |
| `work/r2fexact.c` | Independent brute-force C program (Legendre digit sums from scratch) |

---

Sources: Round 1 output `ROUND1_A.md` · erdosproblems.com/700 · EGRS 1975 · Onishi (via R1's citations)
