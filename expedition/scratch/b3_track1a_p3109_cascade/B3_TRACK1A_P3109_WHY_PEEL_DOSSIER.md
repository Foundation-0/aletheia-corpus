# SOP-29 `B3` Breakthrough Cascade & SOP-27 Why-Peel Dossier: Track 1A `(s=3, p=3109)`, Carry-Harmonic Uniqueness, Morita $\Gamma_p$ Depth-2 Shadow Law, and Odd-Doubling Theorem

**Date:** `2026-12-16` | **Tier:** `SOP-29 B3` (Mathematical Structure & Exact-$\mathbb{Z}/\mathbb{Q}$ Verification Dossier; AlphaXiv/Palomar promotion gated by full-text prior-art & universal Lean audit in §5) | **Oracle Class:** `exact` (pure integer / `fractions.Fraction` / modular arithmetic, `0` floats, `0` bare `assert`s, `3x -I` bit-exact parity) | **Novelty Tag (`Law 4`):** `N1` verified (`N2` candidate pending §5 full-text literature check on Sun/Tauraso/Bala truncated carry-harmonic congruences).

---

## Executive Artifact & Receipt Manifest (`T^0` Primary Inputs + New Cert)

| Stage | Artifact / Receipt | Checks (`FAILURES=0`) | Exact SHA-256 | Core Certified Statement |
|---|---|---:|---|---|
| 0. Inert & $Q_{21}$ Probe | `scratch/track1a_inert_q21_probe_receipt.txt` | `4,948` | `6cf489dabca088bd573109d51fc932a83ab8de65f0885a4f078acfc9ec0a6097` | Sharp inert floor $\lfloor 5r/2\rfloor - 2$; `(4,7)` `+1` lift driven by $W(4,7) = -7/24$. |
| 1. Weighted Harmonic Sweep | `scratch/track1a_weighted_harmonic_receipt.txt` | `13,863` | `680842604c57452cfd80cc798b203561089e564660268c648bfa03b0eff1da2c` | $P_{s,p}(m)\in\mathbb{F}_p[m]$, $\deg\le\lfloor(s-1)/2\rfloor$, $c_0=0$; `(4,7)` unique uniform lift in $s\in[3,12],p\le 61$; `(9,11)=(10,11)` coincidence spotted. |
| 2. Symmetry & $Q_{21}$ Resolution | `scratch/track1a_symmetry_q21_receipt.txt` | `61,532` | `8cb5873efeb9efb607259c8377b529d5954d8f194bca6e4c7e80d40c4f9dd07c` | Carry-Binomial Stirling law $P_{s,p}(m)=\sum_v B_v(\binom{m+v}{v}-1)$; consecutive equality iff carry vectors agree; reflection $a_k(p-s)=k-1-a_k(s)$. |
| 3. Carry-Primes Hunt | `scratch/track1a_b1_carry_primes_receipt.txt` | `6,453` | `194ed6688997024f8baeca6c1126ebbe91b9e51f5d2a2a2ebffdd3f529bfbfa1` | Single-bucket collapse for $s\in\{3,4\}$; predicts `(3,3109)` (`B_1 mod 3109^2 = 3805416`) & `(4,7)` (`B_1 mod 49 = 42`) unique for $p\le 5000$. |
| 4. Out-of-Sample Falsification | `scratch/track1a_p3109_prediction_receipt.txt` | `50,804` | `2e023b34801ad64eee02f88e94aa5d0f617ca0c4b85eba63986fc92df83961b9` | Direct $p$-adic $\Delta_1(3,3109,m)$ confirms $v_{3109}=2$ at $m\in\{-2,-1,1,2,7,137,2026\}$ (`>=3` at $m=0$) vs `1` at controls `3089, 3119`; unique $p\le 15,000$; Tauraso half-sum $=2q_p(2)$. |
| 5. Pure-`Init` Lean PR | `scratch/math0_carry_harmonic_pr_receipt.txt` (`Foundation-0/math0#129@8c08622f`) | `93,368` + `31 []` Lean thms | `6e410bf90c1fea2882ddb27ec73dc3d3a78ca45d1c19ab201a418abe516cd85c` | `0` warn, `AXIOMS_NONEMPTY=0`, `leanchecker --fresh RC0`; kernel-checks Carry-Binomial law, `(3,3109)` & `(4,7)` uniqueness $p\le 15,000$, out-of-sample $v_{3109}=2$. |
| 6. 5-Lens Neighbor Excavation | `scratch/track1a_p3109_neighbors/track1a_p3109_neighbors_receipt.txt` | `84,724` | `474bc4eb563da4abb5078d653caae48695494c5285bfb2c8ec62c140d6c74b18` | Uniqueness extended to $p\le 40,000$ (`4,201` primes); discovers $Q_{3,3109}(m)=2256m^2+2131m$, $Q_{4,7}(m)=3m^3+3m^2$, and `(6,3109)` top-bucket zero (`Lens 4`). |
| 7. **This `B3` Cascade Cert** | `scratch/b3_track1a_p3109_cascade/b3_track1a_p3109_cascade_receipt.txt` (`verify_morita_depth2_and_doubling.py`) | **`92,777`** | **`404c0b146dfa82a3cd9c7a38c831844bae25c407e3902cad04577946e4da0fc9`** | **Theorem A** (exact 0-free-param 3-source Morita $\Gamma_p$ shadow formula + $\deg Q\le s-1$ + genus-0 $s=1,2$ Euler dualities), **`SOP-25` $Q_{4,7}$ resolution**, **Theorem B** (divisor-refinement & odd-doubling + $\deg P_{6,3109}=1$), **Bonus `U-1`/`U-3`** probe. |

---

## Exact Object Lock (`SOP-29` Reliability Rule #1)

For integer $N \ge 1$, integer $s \ge 1$, and integer $m \in \mathbb{Z}$, define:
$$V(N, m, s) := \sum_{k=0}^{N} \binom{N}{k} (-4)^{N-k} \binom{2k}{k} \binom{mN + sk}{sk},$$
where the generalized polynomial binomial coefficient $\binom{M + t}{t} := \frac{1}{t!}\prod_{j=1}^{t}(M+j)$ evaluates to $(-1)^t\binom{-M-1}{t}$ for $M < 0$ (and $0$ when $t > -M - 1$). For an odd prime $p \ge 5$, define:
$$\Delta_1(s, p, m) := V(p, m, s) - V(1, m, s) \in \mathbb{Z}, \qquad P_{s,p}(m) := \frac{\Delta_1(s, p, m)}{p} \pmod p,$$
$$w_k := \frac{\binom{2k}{k}}{k \cdot 4^{k-1}} \in \mathbb{Q}, \qquad a_k(s, p) := \left\lfloor \frac{sk}{p} \right\rfloor, \qquad B_v(s, p) := \sum_{\substack{1 \le k \le (p-1)/2 \\ a_k(s,p) = v}} w_k.$$
Whenever $P_{s,p}(m) \equiv 0 \pmod p$ uniformly in $m$ (equivalently $B_v(s, p) \equiv 0 \pmod p$ for all $v \ge 1$ when $1 \le s < p$), define the **depth-2 shadow polynomial**:
$$Q_{s,p}(m) := \frac{\Delta_1(s, p, m)}{p^2} \pmod p.$$

---

## Section 1 — Forensic Discovery Timeline (Strict Causal Reconstruction from `T^0`)

No retrospective smoothing: every turning point below is anchored to a primary receipt and SHA-256 certificate.

1. **Anomalous `+1` Lift at `(4, 7)` (`track1a_inert_q21_probe_receipt.txt`, `6cf489da`):**
   While probing the sharp inert valuation floor $v_p((Q_0\Delta)_r) \ge \lfloor 5r/2\rfloor - 2$ for genus-1 CM pairs $s \in \{3, 4\}$, `(s=4, p=7)` jumped one valuation digit above the generic inert ladder `[1, 3, 4, 6, 7]` to `[2, 3, 5, 6, 8, 9]` at odd depths. Direct rational evaluation traced the depth-1 lift to the exact sum $-\frac{\binom{4}{2}}{2\cdot 4^2} - \frac{\binom{6}{3}}{3\cdot 4^3} = -\frac{7}{24}$ ($v_7 = 1$).
2. **Polynomial Law & The `(9, 11) == (10, 11)` Coincidence (`track1a_weighted_harmonic_receipt.txt`, `68084260`):**
   Sweeping $160$ pairs ($s \in [3, 12], p \in [5, 61]$) revealed that $P_{s,p}(m) = (\Delta_1/p)\bmod p$ is a polynomial of degree $\le \lfloor(s-1)/2\rfloor$ with $c_0 = 0$ and $P_{s,p}(1) \equiv -4W(s, p) \pmod p$. Crucially, the sweep uncovered **two distinct puzzles** instead of stopping at `(4, 7)`:
   - `(4, 7)` was the *unique* pair in the $160$-pair grid where *all* coefficients vanished mod $p$ (uniform lift for every $m$), whereas `(5, 23)`, `(6, 13)`, `(9, 11)`, `(10, 11)`, `(12, 19)` lifted only at isolated pointwise roots $m$.
   - Unexpectedly, `(9, 11)` and `(10, 11)` produced the **exact same** polynomial `[0, 2, 10, 6, 4] mod 11`, identical $W = -6127/7680$, and identical nonzero roots `[1, 7]`.
3. **Carry-Binomial Stirling Law (`track1a_symmetry_q21_receipt.txt`, `8cb5873e`):**
   Applying `SOP-25` to the `(9, 11) == (10, 11)` coincidence collapsed the mystery in one equation: every term $k \le (p-1)/2$ contributes $\binom{m+a_k}{a_k} - 1$ weighted by $w_k$, where $a_k = \lfloor sk/p \rfloor$. Both $s=9$ and $s=10$ at $p=11$ share the identical carry vector `a_k = [0, 1, 2, 3, 4]` for $k=1,\dots,5$. Grouping by $a_k = v$ yielded the Carry-Binomial Stirling law:
   $$P_{s,p}(m) = \sum_{v \ge 1} B_v(s, p)\left(\binom{m+v}{v} - 1\right), \qquad c_j(s, p) = \sum_{v \ge j} \frac{|s(v+1, j+1)|}{v!} B_v(s, p) \pmod p,$$
   and the exact reflection identity $a_k(p-s, p) = k - 1 - a_k(s, p)$.
4. **Single-Bucket Collapse & Out-of-Sample Prediction of `(3, 3109)` (`track1a_b1_carry_primes_receipt.txt`, `194ed668`; `track1a_p3109_prediction_receipt.txt`, `2e023b34`):**
   Because $\max_{1\le k\le (p-1)/2} \lfloor sk/p \rfloor = \lfloor(s-1)/2\rfloor = 1$ for $s \in \{3, 4\}$, uniform lifting for ALL $m \in \mathbb{Z}$ collapses to a single scalar condition $B_1(s, p) \equiv 0 \pmod p$. Scanning $p \le 5000$ predicted a brand-new prime **`(s=3, p=3109)`** (`B_1(3, 3109) = 0 mod 3109`, `B_1 mod 3109^2 = 3,805,416`, lift digit `1224`) with zero free parameters. Independent direct $p$-adic evaluation of $\Delta_1(3, 3109, m) \pmod{3109^3}$ confirmed $v_{3109}(\Delta_1) = 2$ at every tested $m \in \{-2,-1,1,2,7,137,2026\}$ (`>=3` at $m=0$), while matched adjacent primes `3089` and `3119` remained at $v_p = 1$. Extended scans confirmed uniqueness of `(3, 3109)` and `(4, 7)` up to $p \le 15,000$ (`1,752` primes), and the Tauraso bridge $\sum_{k=1}^{(p-1)/2}\frac{\binom{2k}{k}}{k 4^k} \equiv 2 q_p(2) \pmod p$ was verified for all $5 \le p \le 1000$.
5. **Machine-Checked Kernel Verification (`Foundation-0/math0#129@8c08622f`, `6e410bf9`):**
   Formalized in Pure-`Init` Lean `4.36.0` (`31` theorems, literal `[]` axioms, `0` warnings, `leanchecker --fresh RC0`, `93,368` independent Python checks).
6. **5-Lens Neighbor Excavation (`track1a_p3109_neighbors_receipt.txt`, `474bc4eb`):**
   Extending the scan to $p \le 40,000$ (`4,201` primes total) confirmed `[3109]` and `[7]` remain unique. Critically, **two new anomalies** surfaced from the 5-Lens sweep:
   - **Lens 1 anomaly:** At depth 2, $Q_{3,3109}(m) = 2256 m^2 + 2131 m \pmod{3109}$ had **degree 2** (jumped from `1`), while $Q_{4,7}(m) = 3 m^3 + 3 m^2 \pmod 7$ had **degree 3** (jumped from `1`) AND a mysterious missing $m^1$ term (double root at $m=0$ plus root at $m=-1$).
   - **Lens 4 anomaly:** Scanning $s \in \{5, 6, 7, 8\}$ up to $p \le 5000$ for top-bucket zeros yielded **exactly one hit**: `3109` re-appearing at `s = 6` (`{'5': [], '6': [3109], '7': [], '8': []}`), whereas `7` did *not* appear at `s = 8`.
7. **Exact Analytical Derivation & Certification of Theorems A & B (`MORITA_DEPTH2_DOUBLING_CERT.json`, `92,777/92,777`, `404c0b14`):**
   Both Lens 1 and Lens 4 anomalies are now **completely proved and verified in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic**:
   - **Theorem A (Exact Morita $\Gamma_p$ Depth-2 Shadow Formula, 0 free parameters):**
     Using the exact constant identity $\sum_{k=0}^N \binom{N}{k}(-4)^{N-k}\binom{2k}{k} = (-1)^N\binom{2N}{N}$ (forcing $\Delta_1(s,p,0) = -(\binom{2p}{p}-2) \equiv 0 \pmod{p^3}$ by Wolstenholme) and the Kazandzidis/Wolstenholme $k=p$ cancellation $\binom{2p}{p}\binom{(m+s)p}{sp} - 2\binom{m+s}{s} \equiv 0 \pmod{p^3}$, we obtain for EVERY prime $p \ge 5$, $1 \le s < p$, and $m \in \mathbb{Z}$:
     $$\Delta_1(s, p, m) \equiv p \sum_{k=1}^{(p-1)/2} W_k^{\text{exact}}\left(\binom{m+a_k}{a_k} - 1\right) + p^2 \underbrace{\sum_{k=1}^{(p-1)/2} w_k H_{sk \bmod p}\, m \binom{m+a_k}{a_k}}_{Q^{(\mathrm{ii})}_{s,p}(m)} + p^2 \underbrace{\sum_{k=(p+1)/2}^{p-1} \tilde{w}_k \left(\binom{m+a_k}{a_k} - 1\right)}_{Q^{(\mathrm{iii})}_{s,p}(m)} \pmod{p^3},$$
     where:
     - $W_k^{\text{exact}} = \frac{1}{p}\binom{p}{k}(-4)^{p-k}\binom{2k}{k} \equiv w_k\bigl(1 + p(2q_p(2) - H_{k-1})\bigr) \pmod{p^2}$,
     - $\binom{mp+sk}{sk} = \binom{m+a_k}{a_k}\frac{\Gamma_p(mp+sk+1)\Gamma_p(1)}{\Gamma_p(mp+1)\Gamma_p(sk+1)} \equiv \binom{m+a_k}{a_k}\bigl(1 + mp\, H_{sk}^{(p)}\bigr) \pmod{p^2}$ with $H_{sk}^{(p)} \equiv H_{sk \bmod p} \pmod p$,
     - $\tilde{w}_{p-j} := \frac{\binom{p}{p-j}(-4)^j\binom{2(p-j)}{p-j}}{p^2} \equiv \frac{2\cdot 4^j}{j^2 \binom{2j}{j}} = \frac{8}{j^3 w_j} \pmod p$ for $1 \le j \le (p-1)/2$, whose total sum satisfies the universal Euler identity $\sum_{k=(p+1)/2}^{p-1} \tilde{w}_k \equiv 8\left(\frac{-1}{p}\right)E_{p-3} \equiv 4\sum_{j=1}^{(p-1)/2}\frac{(-1)^j}{j^2} \pmod p$.

     At any uniform-lift prime ($B_v \equiv 0 \pmod p$ for all $v \ge 1$), the first sum divides by $p$ to produce $Q^{(\mathrm{i})}_{s,p}(m) = \sum_{v \ge 1}\bigl(\frac{B_v^{\text{lift}}}{p} - \sum_{a_k=v} w_k H_{k-1}\bigr)(\binom{m+v}{v}-1)$ (since $2q_p(2) B_v \equiv 0 \pmod p$), giving $Q_{s,p}(m) = Q^{(\mathrm{i})} + Q^{(\mathrm{ii})} + Q^{(\mathrm{iii})}$ with **exact general degree bound $\deg Q_{s,p}(m) \le s - 1$** (from $\deg Q^{(\mathrm{i})} \le \lfloor(s-1)/2\rfloor$, $\deg Q^{(\mathrm{ii})} \le \lfloor(s-1)/2\rfloor + 1$, $\deg Q^{(\mathrm{iii})} \le s - 1$):

     | Uniform-Lift Pair | Source `(i)` (`(ia)` $B_1^{\text{lift}}/p$ + `(ib)` $-\sum w_k H_{k-1}$) | Source `(ii)` (Morita $\Gamma_p$-digamma) | Source `(iii)` (Upper-half double-carry $\tilde{B}_v$) | **Exact Sum $Q_{s,p}(m) \pmod p$** |
     |---|---|---|---|---|
     | **`(3, 3109)`** | `1224m + 2271m = 386m` | `2056m^2 + 1043m` (`a_k=0: 2096m`; `a_k=1: 2056(m^2+m)`) | `200m^2 + 702m` ($\tilde{B}_1=102, \tilde{B}_2=400$, sum `502 = 4*1680 mod 3109`, predicting $E_{3106}\equiv 840$) | **`2256m^2 + 2131m (mod 3109)`** |
     | **`(4, 7)`** | `6m + 3m = 2m` | `0*m^2 + 3m` (`a_k=0: 3m`; `a_k=1: 0` structurally via $H_5 \equiv H_1$) | `3m^3 + 3m^2 + 2m` ($\tilde{B}_2=5, \tilde{B}_3=4$, sum `2 = 8*(-1)*E_4 mod 7`) | **`3m^3 + 3m^2 (mod 7)`** |

     *Bonus Corollary (Genus-0 $s=1, 2$ Duality):* For $s \in \{1, 2\}$, $Q_{1,p} \equiv Q_{2,p} \equiv 0 \pmod p$ for all $p \ge 5$ (`16/16` primes $5 \le p \le 61$), yielding the exact dual identities $\sum_{k=1}^{(p-1)/2} w_k H_k \equiv 0 \pmod p$ and $\sum_{k=1}^{(p-1)/2} w_k H_{2k} \equiv -\sum_{k=(p+1)/2}^{p-1}\tilde{w}_k \equiv -8\left(\frac{-1}{p}\right)E_{p-3} \pmod p$.

   - **`SOP-25` Resolution of the `Q_{4,7}` `[m^1]=0` & `Q_{4,7}(-1)=0` Mystery (`HYBRID_COLLISION_NON_UNIVERSAL`):**
     1. *Structural part:* For `(4, 7)`, $a_k = 1$ has only $k \in \{2, 3\}$ with remainders $r_2 = 1, r_3 = 5 = 7 - 1 - 1$. By harmonic reflection $H_{p-1-r} \equiv H_r \pmod p$, $H_5 \equiv H_1 = 1 \pmod 7$, forcing $[m^2] Q^{(\mathrm{ii})}_{4,7} = H_1(w_2+w_3) = H_1 B_1(4, 7) \equiv 0 \pmod 7$.
     2. *Finite-rational $p=7$ coincidence:* Since $[m^2] Q^{(\mathrm{ii})} = 0$, $c_2 - c_3$ comes solely from the three upper-half weights $\tilde{w}_{p-1} = 4, \tilde{w}_{p-2} = 4/3, \tilde{w}_{p-3} = 32/45$: in exact $\mathbb{Q}$, $c_2 - c_3 = \frac{1}{2}(\frac{4}{3} + \frac{32}{45}) + \frac{5}{6}(4) = \frac{196}{45} = \frac{4\cdot 7^2}{45} \equiv 0 \pmod{49}$.
     3. *Sporadic $m=-1$ hit:* For ALL $p \ge 5$ and $p/2 < s < p$ (`181` checks, $p \le 53$), we proved $\Delta_1(s, p, -1) \equiv p(2 - 4Q_4) + 2p^2(Q_4 - H_s) \pmod{p^3}$ where $Q_4 = (4^{p-1}-1)/p$. At $p=7$, $q_7(2) = 2 \equiv 1/4 \pmod 7$ gives $\Delta_1(s, 7, -1)/49 \equiv 3 - 2H_s \pmod 7$, which hits $0$ at $s=4$ ($H_4 \equiv 5 \pmod 7$); the identical law hits `(10, 17)` (not `(9, 17)`).
     4. *Combined consequence (non-universal):* Together, $c_1 = (c_2 - c_3) - Q_{4,7}(-1) \equiv 0 - 0 = 0 \pmod 7$ (the three sources sum $2 + 3 + 2 = 7 \equiv 0$). Across all $5 \le p \le 101, 3 \le s < p$, `(4, 7)` is the unique pair with $v_p([m^1]\Delta_1) \ge 3$ (`22` pairs reach $v_p \ge 2$), and `(3, 3109)` falsifies universality ($c_1 = 2131 \not\equiv 0$, $Q(-1) = 125 \not\equiv 0$).

   - **Theorem B (Exact Divisor-Refinement & Unique Odd-Doubling Top-Bucket Law):**
     Because $\lfloor \lfloor dsk/p \rfloor / d \rfloor = \lfloor sk/p \rfloor$ for all positive integers $s, d, p, k$:
     $$B_v(s, p) = \sum_{j=0}^{d-1} B_{dv+j}(ds, p) \qquad \text{(exact in } \mathbb{Q} \text{ and } \mathbb{F}_p\text{, verified } 777 \text{ } \mathbb{Q}\text{-checks + } 1,377 \text{ } \mathbb{F}_p\text{-checks)}.$$
     For odd $s = 2m+1$ and $d=2$, every $1 \le k \le (p-1)/2$ satisfies $\frac{2sk}{p} \le s - \frac{s}{p} < s = 2m+1$, so the sub-bucket $B_{2m+1}(2s, p)$ is **identically empty**, yielding the 3-line **Odd-Doubling Top-Bucket Law**:
     $$B_{2m}(2s, p) = B_m(s, p) \qquad \forall \text{ odd } s = 2m+1 \ge 1,\ \forall \text{ odd prime } p$$
     (verified in $\mathbb{Q}$ for $p \le 53$ and $\mathbb{F}_p$ for $p \le 100$ across $s \in \{3, 5, 7, 9\}$). Moreover, $d(s - 2v_{\text{top}}) \le 2 \iff d = 1 \text{ or } (s \text{ odd} \land d = 2)$, proving $(s \text{ odd}, d = 2)$ is the **unique nontrivial top-bucket-preserving multiplier**: for even $s$ ($p > 2s$, e.g. `(4,7) -> (8,7)` where `B_8_7 = [0,2,6,1]` splits $B_1(4,7)=0$ into $6+1 \equiv 0$) and odd $s$ with $d=3$ ($p > 6s$), the top bucket always splits into nonempty pieces (`145` sharpness controls; below-threshold witness `(4,5) -> (8,5)` where $p=5 < 8$ leaves `B_2(8,5)=0`). Directly evaluating $\Delta_1(6, 3109, m) \pmod{3109^2}$ at $m \in \{0, 1, 2, 3, -1, 7\}$ confirms **$P_{6, 3109}(m) = 2631 m \pmod{3109}$ (degree 1, dropped from generic degree 2; second difference `0` vs `655 != 0` at control `p = 3119`)**.

---

## Section 2 — Full `SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peeling

### Stage A $\to$ Stage B Bare-Operator Distillation
- **Surface labels stripped (`Stage A`):** "Bala supercongruences", "Apéry-like binomial sums", "mysterious `(9,11)/(10,11)` coincidence", "lucky prime `3109`", "`s=6` top-bucket hit".
- **Bare exact operator (`Stage B`, `OP-MORITA-CARRY-FILTRATION`):**
  1. A **$p$-adic valuation staircase** splitting $k \in \{1, \dots, p-1\}$ at the midpoint $(p-1)/2$ into $v_p = 1$ (weight $w_k$) and $v_p = 2$ (dual weight $\tilde{w}_{p-j} = \frac{8}{j^3 w_j}$), with Wolstenholme/Kazandzidis annihilation at the endpoints $k \in \{0, p\}$.
  2. A **floor-carry stratification** $a_k(s, p) = \lfloor sk/p \rfloor$ mapping each term into the polynomial basis $\binom{m+a_k}{a_k}-1$, which is functorial under $s \mapsto ds$ via the exact partition $B_v(s, p) = \sum_{j=0}^{d-1} B_{dv+j}(ds, p)$.
  3. A **Morita $\Gamma_p$-digamma pushforward** $\binom{mp+sk}{sk} = \binom{m+a_k}{a_k}(1 + mp\, H_{sk \bmod p} + O(p^2))$ lifting lower-half terms into $O(p^2)$ with degree $+1$, while upper-half terms enter directly at $O(p^2)$ with degree up to $s - 1$.

### Stage 3 — Retrodictive Future-Back Inversion
> *Standing in the solved theory where every $p$-adic hypergeometric difference $V(p,m,s) - V(1,m,s)$ is decomposed in the canonical $\Gamma_p$-carry basis $\bigl(\binom{m+a_k}{a_k}, H_{sk \bmod p}, \tilde{w}_k\bigr)$ — looking back at standard supercongruence searches, what obvious collective defaults were hiding right in front of us?*

Three era-wide defaults immediately crystallize:
1. **Default D1 (Pointwise-$m$ Blindness):** Treating $m$ as a fixed constant (`m=0` or `m=1`) instead of an algebraic polynomial variable over $\mathbb{F}_p[m]$, which hides the Stirling/carry-bucket decomposition and conflates pointwise roots with uniform lifts.
2. **Default D2 (Mod-$p^2$ Truncation Blindness):** Dropping the upper half $k > (p-1)/2$ as "$O(p^2)$ noise", which misses that the upper half carries a clean dual weight $\tilde{w}_{p-j} = \frac{2\cdot 4^j}{j^2\binom{2j}{j}}$ AND governs the top degree $s-1$ of the depth-2 shadow $Q_{s,p}(m)$.
3. **Default D3 (Isolated-$s$ Sweeping):** Scanning $s = 3, 4, 5, 6, \dots$ as independent parameters without applying the floor-refinement functor $s \mapsto ds$, missing exact algebraic inheritance like $B_2(6, p) = B_1(3, p)$.

### Stage 4 — Self-Directed Recursive "Why?" Peeling to Mathematical Bedrock

Each layer below peels at least one concrete assumption retained by the previous layer, classifies its outputs under the `SOP-27` three-way partition (`BuildableFalsifiable` / `PhysicalBedrockWall` / `UnfalsifiableMetaphysics`), and halts deterministically when `countBuildable = 0` or a bedrock wall is hit.

| Layer | Peeled Assumption (from Prior Layer) | Exact Mathematical Mechanism Uncovered | `SOP-27` Class | Concrete Falsifier / Verification Status |
|---|---|---|---|---|
| **Why #1** | Fixed-$m$ evaluation (`m=0,1`) suffices to classify supercongruence lifts. | $P_{s,p}(m) = \sum_{v \ge 1} B_v(s, p)(\binom{m+v}{v}-1)$ over $\mathbb{F}_p[m]$; `(9,11)=(10,11)` iff carry lists agree; uniform lift for $s\in\{3,4\}$ collapses to single scalar $B_1(s,p)\equiv 0 \pmod p$, predicting `(3, 3109)` out-of-sample. | `BuildableFalsifiable` (`+1`) | Falsified if $v_{3109}(\Delta_1(3,3109,m)) < 2$ at any $m$ -> **VERIFIED** (`50,804` checks + `31 []` Lean thms). |
| **Why #2** | At uniform-lift primes, $Q_{s,p}(m)$ should just be the $p$-adic lift $B_1^{\text{lift}}/p \cdot m$ of degree $1$. | **Falsified by Lens 1** (`deg 2` at `3109`, `deg 3` at `7`)! Exact mod-$p^3$ expansion reveals **3 sources**: `(i)` lower-half $O(p)$ weight drift, `(ii)` lower-half Morita $\Gamma_p$-digamma $w_k H_{sk \bmod p} m\binom{m+a_k}{a_k}$, `(iii)` upper-half double-carry $\tilde{w}_k(\binom{m+a_k}{a_k}-1)$, fixing $\deg Q_{s,p} \le s-1$ and reproducing `2256m^2+2131m` & `3m^3+3m^2` with `0` free parameters. | `BuildableFalsifiable` (`+1`) | Falsified if any single digit of $Q_{3,3109}$ or $Q_{4,7}$ or general mod-$p^3$ residual ($p\le 23, 1\le s<p$) differs -> **VERIFIED** (`92,777` checks, `404c0b14`). |
| **Why #3** | Each index $s$ has independent carry-bucket zeros (`3109` appearing at `s=6` looks accidental). | Exact floor-refinement $B_v(s,p)=\sum_{j=0}^{d-1} B_{dv+j}(ds,p)$ plus midpoint bound $\frac{2sk}{p} < s$ proves $B_{2m}(2s,p) = B_m(s,p)$ identically for all odd $s=2m+1$ — and $(s\text{ odd}, d=2)$ is the *unique* nontrivial top-bucket-preserving multiplier (even $s$ splits for $p>2s$, explaining `(8,7)`!). | `BuildableFalsifiable` (`+1`) | Falsified if $B_{2m}(2s,p)\ne B_m(s,p)$ in $\mathbb{Q}$ or $\deg P_{6,3109} \ne 1$ -> **VERIFIED** (`P_{6,3109}(m)=2631m`, deg 1 vs deg 2 control `3119`). |
| **Why #4** | Extra zeros in $Q_{4,7}(m) = 3m^3+3m^2$ (`[m^1]=0`, `Q(-1)=0`) might reflect a hidden universal symmetry of uniform-lift primes. | Peeling splits genus-0 ($s\in\{1,2\}$: universal $Q\equiv 0 \implies$ exact harmonic-Euler identities $\sum w_k H_k \equiv 0$, $\sum w_k H_{2k}\equiv -8(\frac{-1}{p})E_{p-3}$) from `(4,7)` (`SOP-25` hybrid collision: structural $H_5\equiv H_1$, rational $c_2-c_3 = 196/45 = 4\cdot 7^2/45$, sporadic $3-2H_4\equiv 0$ — same law hits `(10,17)`). | `BuildableFalsifiable` (`+1`) | Falsified as universal symmetry by `(3,3109)` ($c_1=2131\ne 0, Q(-1)=125\ne 0$) and `(9,17)` vs `(10,17)` -> **VERIFIED**. |
| **Why #5** | Since full sums reduce to classical invariants ($\sum w_k \equiv 8q_p(2)$, $\sum\tilde{w}_k \equiv 8(\frac{-1}{p})E_{p-3}$), perhaps $B_1(3,p)$ and $B_1(4,p)$ also reduce to Fermat/harmonic/Euler/Bernoulli/CM traces (possibly split by $p \bmod 12$). | Exact power series is $2\ln\frac{2}{1+\sqrt{1-x}} = \sum_{k\ge 1}\frac{\binom{2k}{k}}{k 4^k}x^k$; mod $p$, $\frac{\binom{2k}{k}}{k 4^k} \equiv \frac{(-1)^k}{k}\binom{(p-1)/2}{k}$. At the complete endpoint $N=(p-1)/2$, $\sum_{k=1}^M \frac{(-1)^k}{k}\binom{M}{k} = -H_M \equiv 2q_p(2)$ closes identically; at incomplete cutoffs $N=\lfloor p/3\rfloor, \lfloor p/4\rfloor$ it is an incomplete alternating binomial sum. Exhaustive 1- & 2-feature search over 12 classical invariants split by $p\bmod 12$ ($7\le p\le 250$) yields `NO_CLASSICAL_REDUCTION` (max match `<= 4/12`). | `BuildableFalsifiable` (`+1`) | Falsified if any fixed rational linear combination of the 12 invariants matches $B_1(3,p)$ or $B_1(4,p)$ on all primes in any mod-12 class -> **TESTED & RULED OUT** (`7<=p<=250`). |
| **Why #6 (STOP)** | *"Why does `p = 3109` (specifically!) satisfy $B_1(3, 3109) \equiv 0 \pmod{3109}$?"* | **Bedrock Wall Reached:** (a) **Algebraic/$p$-adic Bedrock** — Kummer carry valuation $v_p(\binom{p}{k}\binom{2k}{k})\in\{1,2\}$, Morita $\Gamma_p$ digamma expansion, and Wolstenholme $H_{p-1}\equiv 0 \pmod{p^2}$ completely determine the residue function; (b) **Heuristic/Diophantine Bedrock** — absent an algebraic divisibility law, uniform pseudorandomness in $\mathbb{F}_p$ predicts $\sum_{p\le X} 1/p \sim \ln\ln X + O(1)$ sporadic zeros (`ln ln 40000 ≈ 2.36`, matching `1` hit each for $s=3,4$, identical in epistemic character to Wieferich primes `1093, 3511`). Asking for a deeper reason why `3109` itself hits `0` emits `countBuildable = 0` (`UnfalsifiableMetaphysics`). | `PhysicalBedrockWall` -> **DETERMINISTIC HALT** (`shouldContinuePeeling = false`) | Stop cleanly per `SOP-27` Law 4 (zero numerology on `3109 = 53^2 + 3*10^2` or `3109 mod 24 = 13`). |

---

## Section 3 — Process Self-Meta-Reflection (`SOP-29 §2` Questions 1–7)

1. **Causal Reconstruction (Logical Dependency vs Workflow Intervention):**
   - *Logical dependencies:* `(4, 7)` $-7/24$ observation $\to$ polynomial law $P_{s,p}(m) \in \mathbb{F}_p[m]$ $\to$ Carry-Binomial Stirling law $\to$ $s \in \{3, 4\}$ single-bucket reduction $B_1(s,p) \equiv 0$ $\to$ out-of-sample prediction of `(3, 3109)` $\to$ depth-2 shadow polynomials $Q_{3,3109}, Q_{4,7}$ $\to$ 3-source Morita $\Gamma_p$ Theorem A + Odd-Doubling Theorem B.
   - *Documented workflow interventions:* (a) `SOP-25` refusal to shrug off the `(9,11)/(10,11)` coincidence generated the Carry-Binomial law; (b) `SOP-29` mandatory 5-Lens Neighbor Excavation (`Lens 1` depth-2 + `Lens 4` `s=5..8`) surfaced BOTH the degree jump (`1 -> 2, 3`) and the `(6, 3109)` echo that directly triggered Theorems A and B; (c) `SOP-25` refusal to hand-wave `[m^1] Q_{4,7} = 0` isolated the exact hybrid collision (`H_5=H_1` + `196/45` + `3-2H_4=0`).
2. **Process Attribution (Why Brute-Force Search Would Have Stopped Cold):**
   A conventional supercongruence search checks $m = 0$ or $m = 1$ for $p \le 100$. At $m = 0$, $\Delta_1 \equiv 0 \pmod{p^3}$ trivially for all $p \ge 5$, hiding everything; at $m = 1$ and $p \le 100$, `(4, 7)` looks like one of six indistinguishable small-prime coincidences (`(5,23), (6,13), (9,11), (10,11), (12,19), (4,7)`), and `3109` is $31\times$ past the scan horizon. Treating $m$ as a **polynomial indeterminate** separated uniform lifts from pointwise roots, collapsed $s \in \{3, 4\}$ to an $O(p)$ linear-time scan (enabling $p \le 40,000$ in seconds), and turned depth-2 evaluation into an exact polynomial fingerprint (`deg 2` vs `deg 3`) that forced the upper-half double-carry terms into view.
3. **Failure & Defect Autopsy ("What exactly could this test distinguish?"):**
   - *Caught during this very cascade (`verify_morita_depth2_and_doubling.py`):* Our initial Theorem B sharpness negative control asserted that doubling an even $s_{\text{even}}$ splits its top bucket into two nonempty sub-buckets whenever $p > s_{\text{even}}$. Running `require()` immediately failed at `(s_even=4, p=5)` with `sub_counts = [0, 1]`! Why? Because the sub-bucket interval width is $p / (2 s_{\text{even}})$, which only guarantees nonemptiness for $p > 2 s_{\text{even}}$ (at $p=5 < 8$, `B_2(8,5) = 0` and `B_3(8,5) = B_1(4,5)`). Similarly, odd tripling requires $p > 6 s_{\text{odd}}$ for guaranteed nonempty upper sub-bucket width $p/(6 s_{\text{odd}}) > 1$. That single `require()` trap prevented an over-strong quantifier from entering our Lean blueprint!
   - *Earlier defect lesson:* Testing `B_1(3,p)` against classical invariants only on pooled primes could miss a congruence holding per residue class $p \bmod 12$ (e.g. quadratic/cubic splitting); splitting by $p \bmod 12 \in \{1, 5, 7, 11\}$ and adding $E_{p-3}, B_{p-3}, a_p(E_3), a_p(E_4)$ closed that gap.
4. **Ontological / Structural Implication:**
   The entire three-theorem ladder exists because $\binom{mp+sk}{sk}$ factorizes multiplicatively across the two $p$-adic worlds — the **discrete carry quotient** $\binom{m+\lfloor sk/p\rfloor}{\lfloor sk/p\rfloor}$ and the **continuous Morita $\Gamma_p$-analytic unit** $\prod_{p\nmid j}(1+mp/j)$ — while the outer weight $\binom{p}{k}\binom{2k}{k}$ creates a sharp two-step valuation wall at the midpoint $k = (p-1)/2$.
5. **Pattern & Generality Implication (and Explicit Boundary of Transfer):**
   - *Predicts:* Any binomial hypergeometric sum $\sum_{k=0}^p \binom{p}{k} c^{p-k} f(k) \binom{mp+sk}{sk}$ with $v_p(f(k))$ jumping at a rational fraction $\alpha p$ will exhibit (i) a depth-1 Carry-Binomial polynomial of degree $\le \lfloor \alpha s \rfloor$, (ii) a depth-2 Morita $\Gamma_p$ + upper-carry shadow of degree $\le s - 1$, and (iii) an exact divisor-refinement functor $B_v(s, p) = \sum_{j=0}^{d-1} B_{dv+j}(ds, p)$ with unique top-bucket preservation whenever $\alpha = 1/2$, $s$ is odd, and $d = 2$.
   - *Where we MUST stop inferring:* Do NOT infer from $B_1(3,3109) \equiv 0 \pmod{3109}$ that depth-2 step $\Delta_2^{\text{step}} = V(p^2,m,s) - V(p,m,s)$ automatically lifts an extra digit beyond controls (Lens 1 explicitly falsified this at `(4, 7)`: step valuation `3` also occurs at controls `(4,11)` and `(3,11)`!), nor that $B_1(s,p)=0$ ever triggers a Wieferich double-lift $B_1 \equiv 0 \pmod{p^2}$ (`0` hits up to $p \le 40,000$).
6. **Four Concrete Falsifiable Open Questions (with Small-Scale Kill Gates):**
   - **OQ-1 (Next Sporadic Zero for $s=3, 4$):** Does a second prime $p \in (40000, 10^6]$ satisfy $B_1(3, p) \equiv 0 \pmod p$ or $B_1(4, p) \equiv 0 \pmod p$? *Falsifier/Test:* $O(p)$ modular recurrence in C/C++ across $40,000 < p \le 10^6$ (predicted expected count $\approx \ln(\ln 10^6 / \ln 40000) \approx 0.26$ per $s$, so `0` or `1` hit).
   - **OQ-2 (Other Odd-Doubling Echoes for $s \in \{5, 7, 9\}$):** Does there exist a prime $p \le 10^5$ where $B_2(5, p) \equiv 0 \pmod p$ (forcing $\deg P_{10, p} \le 3$ via $B_4(10, p) = B_2(5, p)$) or $B_3(7, p) \equiv 0 \pmod p$ (forcing $\deg P_{14, p} \le 5$)? *Falsifier/Test:* Direct $O(p)$ scan + $\Delta_1(2s, p, m) \pmod{p^2}$ degree check on any hit.
   - **OQ-3 (3-Step Generalization of Midpoint Carry Cutoff):** For the cubic/Apéry variant replacing $\binom{2k}{k}$ by $\binom{3k}{k}\binom{2k}{k}$ (whose valuation jumps at $k = \lfloor p/3 \rfloor$ and $k = \lfloor 2p/3 \rfloor$), does $d$-tupling preserve the top bucket of the first tier iff $s \equiv 1 \pmod 3$ and $d \in \{2, 3\}$? *Falsifier/Test:* Exact floor check on $5 \le p \le 100$ + direct $\Delta_1 \pmod{p^2}$ evaluation.
   - **OQ-4 (Higher-Depth $Q_{s,p}$ Vanishing & $p^3$-Shadow at $m=-1$):** Beyond `(4, 7)` and `(10, 17)`, does the closed form $\Delta_1(s, p, -1) \equiv p(2 - 4Q_4) + 2p^2(Q_4 - H_s) \pmod{p^3}$ (for $p/2 < s < p$) produce additional sporadic $v_p \ge 3$ hits at primes where $q_p(2) \equiv 1/4 \pmod p$? *Falsifier/Test:* Scan all primes $p \le 50,000$ with $4 q_p(2) \equiv 1 \pmod p$ and check if $2 H_s \equiv \frac{2-4Q_4}{p} + 2Q_4 \pmod p$ for any $p/2 < s < p$.
7. **Framework Self-Improvement (`SOP-21` Rule Upgrades with Planted-Defect Acceptance Tests):**
   - **Upgrade U-A1 (Threshold-Exact Quantifier Audit in Sharpness Controls):** Whenever a negative control asserts nonemptiness of a discrete bucket/interval partition for $p > f(s)$, compute the exact interval width $W(p, s)$ and enforce $W(p, s) > 1$ (recording the exact below-threshold boundary witness). *Acceptance test:* Plant `p > s` instead of `p > 2*s` on `even_double_splits` -> must fail on `(s=4, p=5)`.
   - **Upgrade U-A2 (Mandatory Residue-Class Splitting on Classical-Invariant Non-Reduction Audits):** Never declare `NO_CLASSICAL_REDUCTION` for a mod-$p$ arithmetic sequence from a pooled regression alone; require splitting by the conductor of all tested CM/Dirichlet characters (here $p \bmod 12$). *Acceptance test:* Plant a synthetic target equal to $a_p(E_3) \pmod p$ for $p \equiv 1 \pmod 3$ and $q_p(2)$ for $p \equiv 2 \pmod 3$ -> pooled check misses it, mod-12 split MUST detect `100%` match.

---

## Section 4 — Cross-Pillar Exact-Operator Bridges (`Law 5`, Stage A $\to$ B, Zero Smuggling)

| Target Track / Pillar | Shared Bare Operator (`Stage B`) | Exact Transfer / Positive Bridge | Explicit Negative Boundary (`LAW5_NO_FORCED_BRIDGE`) |
|---|---|---|---|
| **1. Genus-1 CM ASD & $Q_{21}$ Cancellation (`Track 1A`, `E_3, E_4`)** | Depth-1 carry lift $v_p(\Delta_1) = 2$ feeds the two-step inert coupling $B_r + p^5 A_{r-2} = (Q_{21})_r$ at $s \in \{3, 4\}$. | Explains why `(4, 7)` elevates raw $\Delta_r$ at odd depths (`[2,3,5,6,8,9]`) while $(Q_0\Delta)_r$ remains locked to $\lfloor 5r/2\rfloor - 2$ (`[3,5,8,10,13]`). | **Sharp obstruction:** At depth 1, $B_1(3,p)$ and $B_1(4,p)$ do **not** reduce to $a_p(E_3)$ or $a_p(E_4)$ (even split by $p \bmod 12$); the uniform-lift prime `3109` ($3109 \equiv 1 \pmod{12}$, $53^2 + 3\cdot 10^2 = 3109$) is **ordinary** for $E_3$, NOT supersingular/inert! |
| **2. Faulhaber $K=p-1$ Wall & $p^2$ Legendre-Carry Wall (`LPI-93`/`LPI-95`)** | $p$-adic carry-valuation cutoff + Wolstenholme boundary vanishing $H_{p-1} \equiv 0 \pmod{p^2}$ + Morita/Dwork $\Gamma_p$ logarithmic expansion. | Exact shared mechanism at the boundary: Wolstenholme $H_{p-1} \equiv 0 \pmod{p^2}, H_{p-1,2} \equiv 0 \pmod p$ annihilates endpoint blocks in both Kazandzidis $\binom{(m+s)p}{sp}\equiv\binom{m+s}{s}\pmod{p^3}$ and Faulhaber $M_2 = p-1$ congruences. | **Sharp obstruction:** Faulhaber walls arise from an *orphaned Artin-Hasse exponential pole* changing Newton-polygon slope from $1$ to $(p-2)/(p-1)$ (curable via $4^{-(p-1)a}T(a)$), whereas Track 1A's $P_{s,p}/Q_{s,p}$ polynomials arise from *discrete Kummer carries* $\lfloor sk/p\rfloor$ inside a finite hypergeometric sum (no Artin-Hasse twist eliminates $B_1(3,p)$). |
| **3. `all-r` Fuss–Catalan–Quasimodular (`all-r-fcq`, `LPI-81`/`LPI-92`)** | Exact binomial/falling-factorial polynomial filtration (`C(m+v,v)` vs odd falling factorials $Q_j(\theta)$) with sharp degree-jump onset. | Methodological & algebraic parallel: polynomializing the discrete index exposes exact coefficient towers and sharp degree jumps (`k=6` quadratic onset in `all-r-fcq` vs depth-2 upper-carry `deg s-1` onset here). | **Sharp obstruction:** `all-r-fcq` lives in characteristic-0 formal power series $\mathbb{Z}[[x,y]]$ (quasimodular ring $\mathbb{Q}[E_2, E_4, E_6]$), with no mod-$p$ carry stratification or Morita $\Gamma_p$ digamma operator. |
| **4. Neural Quantization / `SiliQuant` / `SphereMap`** | *None.* | *None.* | **Explicit `LAW5_NO_FORCED_BRIDGE` Rejection:** "Carry bucket" $\lfloor sk/p \rfloor$ is a number-theoretic $p$-adic valuation staircase, NOT a vector quantization bin. Zero shared operator; transfer strictly banned. |

---

## Section 5 — `SOP-22` `U-1..U-5` Unlock Frontier, Dependency Map, Lean 4 PR Blueprint, & `B3` Prior-Art Gate

### 5.1 Node-by-Node Symbolic Audit & Dependency Map (`SOP-29` Reliability Rule #5)

| Node | Mathematical Statement | Written Proof | Exact Tested Code (`3x -I`, `0` fail) | Kernel-Checked Pure-`Init` Lean (`[]`) |
|---|---|---:|---:|---:|
| N1 | Carry-Binomial Stirling law $P_{s,p}(m)=\sum_v B_v(\binom{m+v}{v}-1)$ & reflection $a_k(p-s)=k-1-a_k(s)$ | YES | YES (`61,532` + `93,368`) | **YES** (`math0#129`, `31 []`) |
| N2 | Uniqueness of `(3, 3109)` and `(4, 7)` for $p \le 15,000$ (Lean) & $p \le 40,000$ (Python) | YES | YES (`84,724`, $p\le 40,000$) | **YES** ($p\le 15,000$, `math0#129`) |
| N3 | Constant identity $\sum_{k=0}^N \binom{N}{k}(-4)^{N-k}\binom{2k}{k}=(-1)^N\binom{2N}{N}$ & Wolstenholme/Kazandzidis $k\in\{0,p\}$ mod $p^3$ | YES (§1) | YES (`92,777` cert `404c0b14`) | Planned (Follow-up PR #2 below) |
| N4 | Exact 3-source Morita $\Gamma_p$ shadow formula $Q_{s,p} = Q^{(\mathrm{i})} + Q^{(\mathrm{ii})} + Q^{(\mathrm{iii})}$, $\deg Q_{s,p} \le s-1$, exact match at `(4,7)` & `(3,3109)` | YES (§1) | YES (`92,777` cert `404c0b14`) | Planned (Follow-up PR #2 below) |
| N5 | Upper-half duality $\tilde{w}_{p-j} \equiv \frac{2\cdot 4^j}{j^2\binom{2j}{j}}$ & $\sum\tilde{w}_k \equiv 8(\frac{-1}{p})E_{p-3}$, plus genus-0 $s=1,2$ harmonic-Euler congruences | YES (§1) | YES (`92,777` cert `404c0b14`, $p\le 61$) | Planned (Follow-up PR #2 below) |
| N6 | `SOP-25` hybrid-collision resolution of $Q_{4,7}$ (`H_5=H_1`, `196/45=4*7^2/45`, `3-2H_4=0`, `(10,17)` twin) | YES (§1) | YES (`92,777` cert `404c0b14`) | Planned (Follow-up PR #2 below) |
| N7 | Universal Divisor-Refinement $B_v(s,p)=\sum_{j=0}^{d-1} B_{dv+j}(ds,p)$ & Odd-Doubling $B_{2m}(2s,p)=B_m(s,p)$ + parity-multiplier dichotomy + $\deg P_{6,3109}=1$ | YES (§1) | YES (`92,777` cert `404c0b14`) | **READY — 3-line UNIVERSAL Pure-`Init` Lean proof (PR #2)** |

### 5.2 Follow-Up Pure-`Init` Lean 4 PR Blueprint (`Foundation-0/math0`)

**Target Directory:** `studies/bala-morita-depth2-doubling/` (branch `feat/bala-morita-depth2-doubling`, Pure-`Init` Lean `4.36.0`, zero Mathlib, zero `sorry`/`omega`/`simp`, literal `[]` axioms, `leanchecker --fresh RC0`, independent `3x -I` verifier + `SHA256SUMS`).

1. **`UniversalBucketFunctor.lean` (100% Universal — NO Finite Prime Bound!):**
   - `div_mul_floor_partition (s d k p v : Nat) (hd : 0 < d) (hp : 0 < p) : (s * k) / p = v ↔ ((d * s * k) / p) / d = v` (exact Euclidean division identity in Pure-`Init` `Nat`!).
   - `divisor_refinement_bucket_sum (w : Nat → Int) (s d v p : Nat) (hd : 0 < d) (hp : 0 < p) : bucketSum w s p v = ∑ j < d, bucketSum w (d * s) p (d * v + j)` — **universal over arbitrary integer/rational weights and ALL odd $p$!**
   - `odd_doubling_upper_subbucket_empty (m p k : Nat) (hp : p % 2 = 1) (hk : k ≤ (p - 1) / 2) : (2 * (2 * m + 1) * k) / p ≠ 2 * m + 1` (since `2 * (2*m + 1) * k ≤ (2*m + 1) * (p - 1) < (2*m + 1) * p`!).
   - `odd_doubling_top_bucket_eq (w : Nat → Int) (m p : Nat) (hp : p % 2 = 1) (hp0 : 0 < p) : bucketSum w (2 * (2 * m + 1)) p (2 * m) = bucketSum w (2 * m + 1) p m` — **universal 3-line Pure-`Init` theorem!**
   - `top_bucket_preservation_dichotomy (s d : Nat) (hs : 0 < s) (hd : 0 < d) : d * (s - 2 * ((s - 1) / 2)) ≤ 2 ↔ d = 1 ∨ (s % 2 = 1 ∧ d = 2)`.
   - `morita_depth2_carry_degree_bound (s p k : Nat) (hs : 1 ≤ s) (hsp : s < p) (hk : 1 ≤ k) (hkp : k < p) : (s * k) / p ≤ s - 1` (plus lower-half bound `(s * k) / p ≤ (s - 1) / 2` for `k ≤ (p - 1) / 2`).
2. **`MoritaShadowCerts.lean` (Exact Algebraic Shadow Certificates):**
   - Exact kernel-checked 3-source decomposition certificates at `(4, 7)` (`Q_i=[0,2], Q_ii=[0,3], Q_iii=[0,2,3,3], Q_tot=[0,0,3,3]`), `(3, 3109)` (`Q_i=[0,386], Q_ii=[0,1043,2056], Q_iii=[0,702,200], Q_tot=[0,2131,2256]`), `(6, 3109)` (`B_2(6,3109)=0`, `B_1(6,3109)=2631`, linear $P_{6,3109}(m)=2631m$), and the exact rational identity `45 * (196) = 45 * (4 * 7^2)` for $c_2 - c_3 = 196/45$.
   - Exact `SOP-25` half-range identity at `(4, 7)` (`3 - 2*H_4 = 0 mod 7`) and `(10, 17)` twin witness, plus `(4, 7) -> (8, 7)` even-splitting and `(4, 5) -> (8, 5)` sub-threshold boundary witnesses.

### 5.3 `SOP-22` `U-1..U-5` Unlock Frontier
- **`U-1` (Composition Multiply):** Compose Theorem B (`B_2(6,3109) = 0`) with Theorem A's mod-$p^3$ decomposition at `(6, 3109)` to extract the exact $m^2$ shadow lift of $P_{6,3109}$ (currently degree 1 mod $p$, jumping back at mod $p^2$!).
- **`U-2` (Parameter-Free Invariant):** The upper/lower dual weight pair $w_j \cdot \tilde{w}_{p-j} \equiv \frac{8}{j^3} \pmod p$ (`j = 1..(p-1)/2`) is completely independent of $s$ and $p$ (modulo $p$) and links $B_v$ directly to $\tilde{B}_v$.
- **`U-3` ($N^*$ Crossover Break):** Extend the $O(p)$ scan of $B_1(3,p), B_1(4,p)$ to $p \le 10^6$ in compiled C11 to test the $\ln\ln X$ sporadic-zero density prediction (`OQ-1`).
- **`U-4` (Dual `LOCK x KEY`):** Pair the universal Pure-`Init` Odd-Doubling theorem (PR #2) with `Foundation-0/math0#129` (`31 []`) to form a self-contained zero-dependency formal library on Kummer-carry supercongruences.
- **`U-5` (Depth-2 Kill-Gated Strike):** Test `OQ-3` (cubic 3-tier cutoff $\binom{3k}{k}\binom{2k}{k}$ with $\alpha = 1/3$, predicting top-bucket preservation iff $s \equiv 1 \pmod 3, d \in \{2, 3\}$); kill immediately if any counterexample appears on $5 \le p \le 100$.

### 5.4 Honest `B3` Novelty & Prior-Art Gate Checklist (Before Any Palomar / AlphaXiv Promotion)
- **`N0` Classical Ingredients (Explicitly Cited, Never Claimed Novel):**
  - Wolstenholme (1862): $\binom{2p}{p} \equiv 2 \pmod{p^3}$, $H_{p-1} \equiv 0 \pmod{p^2}$, $H_{p-1,2} \equiv 0 \pmod p$.
  - Kazandzidis (1968): $\binom{ap}{bp} \equiv \binom{a}{b} \pmod{p^3}$ for $p \ge 5$.
  - Morita (1975): $p$-adic Gamma function $\Gamma_p$ and digamma $\psi_p(n+1) - \psi_p(1) = H_n^{(p)}$.
  - Tauraso (2010) / Sun–Tauraso (2010, 2011): $\sum_{k=1}^{(p-1)/2} \frac{\binom{2k}{k}}{k 4^k} \equiv 2 q_p(2) \pmod p$ and $\sum_{j=1}^{(p-1)/2} \frac{4^j}{j^2 \binom{2j}{j}} \equiv 4\left(\frac{-1}{p}\right)E_{p-3} \pmod p$.
- **`N1` Verified New Contributions (Candidate `N2` Pending Full-Text Prior-Art Sweep):**
  1. Carry-Binomial Stirling law $P_{s,p}(m) = \sum_v B_v(s,p)(\binom{m+v}{v}-1)$ for Bala's $V(p,m,s) - V(1,m,s)$ and single-bucket uniform-lift collapse for $s \in \{3, 4\}$.
  2. Out-of-sample discovery & uniqueness up to $p \le 40,000$ of the sporadic carry-harmonic primes `(3, 3109)` and `(4, 7)` (no reduction to classical invariants even split mod 12).
  3. Exact 0-free-parameter 3-source Morita $\Gamma_p$ depth-2 shadow formula $Q_{s,p} = Q^{(\mathrm{i})} + Q^{(\mathrm{ii})} + Q^{(\mathrm{iii})}$ with $\deg Q_{s,p} \le s - 1$, explicit decompositions at `(3, 3109)` and `(4, 7)`, and `SOP-25` resolution of `[m^1] Q_{4,7} = 0`.
  4. Universal Divisor-Refinement & Odd-Doubling Top-Bucket Law $B_{2m}(2s, p) = B_m(s, p)$ (unique nontrivial multiplier $(s\text{ odd}, d=2)$) and degree drop $\deg P_{6, 3109} = 1$.
- **Mandatory Pre-Publication Gates (`B3` $\to$ Public):**
  - [ ] Full-text prior-art search across Z.-W. Sun, R. Tauraso, P. Bala, L. Long, and H. Pan papers for any prior appearance of $p = 3109$ as a zero of $\sum_{k=\lfloor p/3\rfloor+1}^{(p-1)/2}\frac{\binom{2k}{k}}{k 4^k} \pmod p$ or the odd-doubling bucket law.
  - [ ] Ship Follow-Up Pure-`Init` Lean PR #2 (`UniversalBucketFunctor.lean` + `MoritaShadowCerts.lean`) to `Foundation-0/math0` with `leanchecker --fresh RC0`.
  - [ ] Run blinded cross-family peer audit (`V2`, distinct model family) and apply `apros` (`SOP-24`) before any AlphaXiv manuscript or external post.
