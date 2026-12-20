# New Lower Bound for $C_{3a}$: $C_{3a} > 1.21418142509597427$

## Result

The Gyarmati-Hennecart-Ruzsa sum-difference constant $C_{3a}$ is the supremum of exponents $c$ such that there exist arbitrarily large finite sets $A, B \subset \mathbb{Z}$ with $|A + B| \ll |A|$ and $|A - B| \gg |A + B|^c$.

We certify an explicit finite GHR seed $V \subset \mathbb{Z}_{\ge 0}$ ($0 \in V$, $|V - V| < 2\max(V) + 1$) achieving
$$C_{3a} > \frac{121418142509597427}{10^{17}} = 1.21418142509597427.$$

This strictly improves:
- the live record `1.214181425095*` of `[Pin2026b]` by `+9.7427 x 10^-13` (and its untruncated certified value `1.21418142509597371019...` by `+5.598 x 10^-16`);
- the entire asymptotic ceiling `1.214181425095973928...` of the 2-variable `(71, 72)` projected semigroup family of `[O2026b]` / `[Pin2026b]` by `+3.42 x 10^-16`;
- the Lean-formalized `[O2026]` bound `1.21418` by `+1.42509597427 x 10^-6`.

## Construction: 2nd-Level Nested Projection + Cyclic Compression

1. **Base semigroup alphabet:** Let $U = 220$ and $S_0 = \langle 4, 5 \rangle \cap [0, U] = [0, 220] \setminus \{1, 2, 3, 6, 7, 11\}$, with $|S_0| = 215$ and $0 \in S_0$.
2. **1st-level 2-variable projection ($M_1$):** With $(a_1, b_1) = (71, 72)$ and integer weights $(w_1, w_2) = (16081466450610438, 16088727277398987)$, set
   $$M_1 = \{ 71 s + 72 t : s, t \in S_0 \} \subset [0, 31460],$$
   with digit cost $c_1(x) = \min \{ w_1 s + w_2 t : s, t \in S_0,\; 71 s + 72 t = x \}$.
3. **2nd-level nested projection ($M_2$):** With coprime $(A, B) = (14035, 14036)$, project $M_1 \times M_1$ into $\mathbb{Z}$ via
   $$M_2 = \{ 14035 x + 14036 y : x, y \in M_1 \} \subset [0, B_2], \qquad B_2 = 883{,}113{,}660,$$
   with digit cost $c_2(m) = \min \{ c_1(x) + c_1(y) : x, y \in M_1,\; A x + B y = m \}$. Note $0 \in M_2$ and $c_2(0) = 0$.
4. **Finite-$N$ cost-bounded vector set ($\mathcal{V}_N$):** Let $D_2 = M_2 - M_2$ and $S_2 = M_2 + M_2$, with minimum pair costs $\kappa_2(d)$ and $\mu_2(z)$. Set target rational $\Theta = 121418142509597427 / 10^{17}$, induced ratio
   $$R = \frac{1}{2 - \Theta} = \frac{100000000000000000}{78581857490402573},$$
   sum tilt $\tau = 10^{-17}$, difference tilt $\tau_D = R \tau$, and block length $N = 10^{30}$. Define
   $$Z_{D2} = \sum_{d \in D_2} e^{-\tau_D \kappa_2(d)}, \qquad Z_{S2} = \sum_{z \in S_2} e^{-\tau \mu_2(z)}.$$
   With $p_d = e^{-\tau_D \kappa_2(d)} / Z_{D2}$, set symmetric floored counts $n_d = \lfloor N p_d \rfloor$ ($d \ne 0$), $n_0 = N - \sum_{d \ne 0} n_d$, and $L = \sum_{d > 0} n_d \kappa_2(d) \in \mathbb{Z}_{\ge 0}$. Define
   $$\mathcal{V}_N = \left\{ a \in M_2^N : \sum_{i=0}^{N-1} c_2(a_i) \le L \right\} \subset [0, B_2]^N, \qquad \mathcal{D}_N = \mathcal{V}_N - \mathcal{V}_N, \qquad \mathcal{S}_N = \mathcal{V}_N + \mathcal{V}_N.$$
5. **Bertrand-prime cyclic compression and dilation ($V = 2U$):**
   - Because $|\mathcal{D}_N| > 2 B_2 + 1$ (explicitly verified), Bertrand's postulate gives a prime $p$ with $|\mathcal{D}_N| + 2 B_2 + 1 < p < 2(|\mathcal{D}_N| + 2 B_2 + 1) < 4 |\mathcal{D}_N|$.
   - Since $p > 2 B_2$, for any distinct $d, d' \in \mathcal{D}_N \subset [-B_2, B_2]^N$ there is a coordinate $i$ with $0 < |d_i - d'_i| \le 2 B_2 < p$, so $d - d' \not\equiv 0 \pmod p$. For uniform $w \in (\mathbb{Z}/p\mathbb{Z})^N$ and $\phi_w(x) = \sum_{i=0}^{N-1} w_i x_i \pmod p$, $\Pr_w(\phi_w(d) = \phi_w(d')) = 1/p$.
   - Writing $R_w(r) = |\{d \in \mathcal{D}_N : \phi_w(d) = r\}|$, we have $\mathbb{E}_w[\sum_r R_w(r)^2] = |\mathcal{D}_N| + |\mathcal{D}_N|(|\mathcal{D}_N| - 1)/p < 2|\mathcal{D}_N|$. Choosing $w^*$ with $\sum_r R_{w^*}(r)^2 < 2|\mathcal{D}_N|$ and applying Cauchy-Schwarz gives $|\phi_{w^*}(\mathcal{D}_N)| > |\mathcal{D}_N| / 2$.
   - Lifting $\phi_{w^*}(\mathcal{V}_N)$ canonically to $U \subseteq \{0, 1, \dots, p - 1\}$ and setting $V = 2 U \subset \mathbb{Z}_{\ge 0}$ gives:
     - $0 \in V$,
     - $|V - V| = |U - U| \ge |\phi_{w^*}(\mathcal{D}_N)| > |\mathcal{D}_N| / 2 > B_2 \ge 1$ (so $\max(U) \ge 1$),
     - $|V + V| = |U + U| \le 2|\phi_{w^*}(\mathcal{S}_N)| \le 2|\mathcal{S}_N|$,
     - $|V - V| \le 2\max(U) + 1 < 4\max(U) + 1 = 2\max(V) + 1 < 4 p < 16 |\mathcal{D}_N|$.
   - Applying the `[GHR2007]` seed lemma to $V$:
     $$C_{3a} \ge 1 + \frac{\log(|V - V| / |V + V|)}{\log(2\max(V) + 1)} > 1 + \frac{\log|\mathcal{D}_N| - \log|\mathcal{S}_N| - \log 4}{\log|\mathcal{D}_N| + \log 16},$$
     which exceeds $\Theta$ whenever
     $$\log|\mathcal{D}_N| - R \log|\mathcal{S}_N| > R \big(\log 4 + (\Theta - 1) \log 16\big) = R (4\Theta - 2) \log 2.$$

## Proof Outline (Verified Without Floats)

1. **Exact upper bound on $Z_{S2}$:** Using the one-directional dropped set $\mathcal{L}_S^+ = \{(u, v) \in S_1 \times S_1 : (u - B, v + A) \in S_1 \times S_1,\; \mu_1(u) + \mu_1(v) > \mu_1(u - B) + \mu_1(v + A)\}$,
   $$Z_{S2} \le Z_{S1}^2 - \sum_{(u, v) \in \mathcal{L}_S^+} e^{-\tau(\mu_1(u) + \mu_1(v))}.$$
2. **Exact lower bound on $Z_{D2}$:** Using $\max_i t_i \ge \sum_i t_i - \sum_{i < j} \min(t_i, t_j)$ over all collision shifts $k = 1, 2, 3, 4$ ($k_{\max} = \lfloor (\max D_1 - \min D_1) / A \rfloor$),
   $$Z_{D2} \ge Z_{D1}^2 - \sum_{k=1}^{4} \sum_{\substack{(u, v) \in D_1 \times D_1 \\ (u - k B, v + k A) \in D_1 \times D_1}} \min\big(e^{-\tau_D(\kappa_1(u)+\kappa_1(v))},\; e^{-\tau_D(\kappa_1(u-kB)+\kappa_1(v+kA))}\big).$$
3. **Finite-$N$ Stirling and Chernoff bounds:** With $K = |D_2| \le |D_1|^2$,
   $$\log |\mathcal{D}_N| \ge N \log Z_{D2} + 2 R \tau L - K\left(\log 3 + \frac{1}{2}\log N + Z_{D2}\right), \qquad \log |\mathcal{S}_N| \le N \log Z_{S2} + 2 \tau L.$$
   Subtracting $R$ times the second inequality from the first cancels $2 R \tau L$ identically:
   $$\log |\mathcal{D}_N| - R \log |\mathcal{S}_N| \ge N(\log Z_{D2} - R \log Z_{S2}) - K\left(\log 3 + \frac{1}{2}\log N + Z_{D1}^2\right).$$

## Verification

Run the standalone, zero-dependency, zero-float Python 3 verifier:

```bash
python3 -W error verify_c3a.py
```

Observed results (`~1.08s` total runtime, zero warnings, AST-certified zero floats):
- Per-coordinate margin: $\Delta_{\text{lo}} = \log Z_{D2}^{\text{lo}} - R \log Z_{S2}^{\text{hi}} > +0.189188 \times 10^{-15}$
- Main term: $N \Delta_{\text{lo}} > 189{,}188{,}668{,}140{,}474$
- Stirling finite-$N$ penalty upper bound: $< 2{,}602{,}852{,}870{,}306$
- Cyclic-compression penalty upper bound: $< 3$
- Net log margin: $\log|\mathcal{D}_N| - R \log|\mathcal{S}_N| - R(4\Theta - 2)\log 2 > 186{,}585{,}815{,}270{,}166 > 0$
- Planted negative controls rejected: **7/7** (overclaimed $\Theta$, non-coprime $(A, B)$, too-small $N$, corrupted semigroup, bad 2nd-level scale, unprojected $M_1$ ceiling, and missing $0$ in $S_0$).
