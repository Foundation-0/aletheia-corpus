# Turan's Pure Power Sum Constant (`C_42a`): Uniform Lower Bound `R_n >= 5037/10000 = 0.5037`

This repository provides a self-contained mathematical proof, an exact integer-interval cover certificate (`cert_5037_10000.txt.gz`), and a standalone pure-Python 3 standard-library zero-float verifier (`verify_c42a.py`) establishing the uniform lower bound

$$R_n := \min_{\max_i |z_i| = 1} \max_{1 \le k \le n} \left|\sum_{i=1}^n z_i^k\right| \ge \frac{5037}{10000} = 0.5037 \qquad (\forall n \ge 1),$$

and hence $C_{42} = \limsup_{n \to \infty} R_n \ge 5037/10000 = 0.5037$ for Turan's pure power sum problem (`teorth/optimizationproblems` constant `42a`, Erdos problem #519). This improves the previous candidate lower bound $12583/25000 = 0.50332^*$ (`[Du2026-42a]`) by $+0.00038$ (+11.45% in margin above $1/2$).

## Quick Verification

Requires only Python 3.10+ standard library (zero external packages, zero floating-point arithmetic, zero `math` module):

```bash
python3 verify_c42a.py cert_5037_10000.txt.gz
```

Expected output (verified on Apple Silicon Mac mini, Python 3.12):
- AST zero-float / zero-math / zero-`/` self-audit: PASS
- Certificate certified: `R_n >= 5037/10000 (0.5037)` across 11 contiguous slabs covering $t \in [0, 5233/10^6]$ and 324,036 leaves (`R0=2452, R1=75, R2=8419, R3=313090`)
- Planted-error negative controls: 7/7 rejected
- Runtime: ~16.0 s total (~15.75 s verification + ~0.25 s negative controls), peak RSS ~129 MB

## Mathematical Proof Overview

Assume for contradiction that $z_0, \dots, z_{n-1} \in \mathbb{C}$ satisfy $z_0 = 1$, $|z_i| \le 1$, and $|s_l| = \left|\sum_{i=0}^{n-1} z_i^l\right| \le q = 5037/10000$ for all $1 \le l \le n$. Following Biro's summed Newton identities and the first-escape framework of `[C42rev26]`, `[Feng2026c42]`, `[Eri42a2026]`, and `[Du2026-42a]`, we tighten four analytic components:

1. **First-escape setup and constants**: With $r = 1/\sqrt{2}$ ($r^2 = 1/2$), $\xi = q^2 - 1/4 = 371369/10^8$, and $c = 9652/10000$ (satisfying $q^2 < 4c^2(1-c^2)$, checked in exact integers), there exists a minimal escape index $k \in \{2, \dots, n-1\}$ where $\operatorname{Re}(b_k \overline{C_{k-1}}) < r a_k X_{k-1}$. Pre-escape monotonicity gives $\delta_j := X_j - r A_j \ge 1 - r$, $\delta_j - \delta_{j-1} \ge \eta_j \ge 0$, $s := X_{k-1}/A_{k-1} = r + t$ with $t \in (0, (q-1/2)/r) \subset (0, 5233/10^6)$, and $h := |U_k|/V_k \in [c, 1]$.

2. **Tighter harmonic bound on $1/k$ ($\alpha = 5/8, \lambda = 17/200$)**: Using AM-GM $2 X_{j-1} j \eta_j \le (\lambda X_{j-1} + \frac{1}{2\lambda} j \eta_j)^2$ with $\lambda = 17/200$ and verifying $r(r + 17/200) + \sqrt{\xi} \le 5/8 = \alpha$ in exact directed intervals, telescoping by $c_{\mathrm{Harm}}(m) = \prod_{j=1}^m (1 + \frac{5}{8j})$ yields $1/c_{\mathrm{Harm}}(k-1) \le c_0 t$, where $c_0 = \frac{8}{5}(r + \frac{17}{200}) + \frac{800}{221}$. Two exact nonnegative-coefficient polynomial identities (checked in `verify_c42a.py`) prove:
   - $(8j + 5)^8 \ge 8^8 j^3 (j + 1)^5$ for all $j \ge 1$ ($c_{\mathrm{Harm}}(m)^8/(m+1)^5$ is increasing), and
   - $8^8 j (j + 1)^5 (j^2 + 1) \ge (8j + 5)^8$ for all $j \ge 1$, together with $(1 - \frac{2}{j})(1 + \frac{1}{j^2}) \le 1 - \frac{2}{j+1}$ for $j \ge 3$.
   Exact big-integer evaluation at $m = 100$ certifies $c_{\mathrm{Harm}}(m)^8 / (m+1)^5 \le 97/40$ for all $m \ge 0$, hence $(1/k)^5 \le \frac{97}{40}(c_0 t)^8$.

3. **Exact Abel summation in $Q_0$ and $\theta \ge 1/k$**: Writing $\theta := \frac{\sum_{j=0}^{k-1} \delta_j}{k t A}$, since $\delta_{k-1} = t A$ and $\delta_j \ge 1 - r > 0$, we have $\theta \in [1/k, 1]$. Using $\eta_j \le \delta_j - \delta_{j-1}$ and summation by parts gives the exact bound
   $$\sum_{j=1}^{k-1} j \eta_j \le \sum_{j=1}^{k-1} j (\delta_j - \delta_{j-1}) = k \delta_{k-1} - \sum_{j=0}^{k-1} \delta_j = k t A (1 - \theta),$$
   replacing the previous $2(1 - 1/k)t$ term in $Q_0$ by $2(1 - \theta)t$:
   $$Q_0 := 2 \xi v_- + 2(1 - \theta) t - 2 q^2 (1 + r) (\theta - 1/k) t.$$

4. **Exact monotone variance bound for $M_2/(k^2 A)$**: Since $0 \le X_0 \le X_1 \le \dots \le X_{k-2} \le s A$ with $\sum_{j=1}^{k-1} X_{j-1} = v_- k A$, decomposing $X_{j-1} = \sum_{m=1}^j \Delta_m$ ($\Delta_m \ge 0$) and applying the exact polynomial identity
   $$48 \left(\frac{k^3}{48} + \frac{k^2 w}{16} - \sum_{r=1}^{w} \left(\frac{k}{2} - r\right)^2\right) = (k - w)(k - 4w)^2 + 8w\bigl(3(k - w) - 1\bigr) > 0 \qquad (1 \le w \le k - 1)$$
   gives $\sum_{j=1}^{k-1} X_{j-1}(j - k/2)^2 \le (\frac{s}{48} + \frac{v_-}{16}) k^3 A$, tightening the $s/12$ variance factor in the second-moment bounds `m2b` and `m2a` ($c = 1/2$) by nearly 30%.

5. **Adaptive 8D preorder cover**: Combining Disk 1, Disk 2, outer-arc exclusion ($|\operatorname{Im}(y)| \le 44/100$), and Rules 0-3 (empty slack, $|w_0| > q$, disk disjointness, and separating hyperplane) over 11 contiguous $t$-slabs with adaptive $t$-splitting inside each slab refutes the entire parameter space in 324,036 leaves.

## Files

- `verify_c42a.py`: Standalone pure-Python 3 stdlib zero-float verifier with AST self-audit and 7 planted-error negative controls.
- `cert_5037_10000.txt.gz`: Compressed 11-slab, 324,036-leaf preorder binary split tree certificate.
- `search_cert.c`: C99/int128 strong-branching certificate generator used to discover `cert_5037_10000.txt.gz`.
- `SHA256SUMS.txt`: SHA-256 checksums of all artifacts.

## AI Assistance Disclosure

Prepared with AI assistance under human direction and review (Nakul Tiruviluamala). The analytic reduction, polynomial identities, certificate generator, and standalone zero-float verifier were developed with AI assistance and verified via exact integer interval arithmetic, AST zero-float auditing, and 7/7 planted-error negative controls.
