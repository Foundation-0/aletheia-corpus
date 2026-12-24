# I. Universal Wilkinson-Tube Sign-Stability & Optimal Two-Tier Escalation Law

The common mathematical object is a **discontinuous decision applied to an approximately evaluated continuous operator**.

The five tracks differ in their operators, admissible perturbations, representations, and decision boundaries. Their certification problem admits one formulation.

## 1. Stage A — Exact operators and decision boundaries

Let \(X\) be a set of mathematical instances, \(R\) a space of representations, and
\[
\pi:R\longrightarrow X
\]
the interpretation map.

Let \(F:X\to V\) be an exact operator into a finite-dimensional real normed space, and let \(\ell:V\to\mathbb R\) be a continuous decision functional.

Define
\[
\Phi=\ell\circ F,\qquad
\Sigma=\Phi^{-1}(0),\qquad
D(x)=\operatorname{sgn}\Phi(x).
\]

The formulation accommodates multiple simultaneous decisions by taking a family \((\Phi_j)_{j\in J}\).

| Track | Exact decision functional | Decision boundary |
|---|---|---|
| V2 passivity | \(\inf_{\|v\|=1}\langle v,Hv\rangle\) | Loss of positive definiteness |
| V2 resonance | \(\sigma_{\min}(Y_{II})\) | Singular internal operator |
| V4 LAPACK/grid | Minimum Rayleigh quotient of the relevant self-adjoint operator | Zero eigenvalue |
| V4 orbital | \(\min_{t\in I}(\|r(t)\|^2-R^2)\) | Grazing conjunction |
| V5 output/router | \(z_i-z_j\) for selected versus excluded indices | Pairwise decision tie |
| V5 PC-WSC | \(\lambda_{\min}(H+aI)\) | Loss of positive definiteness |
| V6 bootstrap | \(\inf_{\|p\|=1}L_{E,m_2}(p^2)\) | Degenerate moment form |
| V7 determinant | \(\omega(u,v)\), for a fixed oriented area form \(\omega\) | Linear dependence |

For AC power flow, root existence additionally requires an existence certificate. A small Newton residual alone cannot certify existence.

For orbital conjunctions, temporal discretization belongs in the error model alongside arithmetic error.

## 2. Stage B — The exact theorem

**Theorem.** Let an approximate evaluation produce an observable record \(o\), including the scalar result \(\widehat\Phi\).

Let \(\mathcal U_\varepsilon(o)\subseteq X\) denote all exact instances compatible with the observations and certified perturbation assumptions.

Assume the actual instance belongs to this set. Define
\[
\mathcal E_\varepsilon(o)
=\{\Phi(y)-\widehat\Phi:y\in\mathcal U_\varepsilon(o)\}.
\]

The smallest symmetric certified error radius is
\[
\boxed{\rho_\varepsilon(o)=
\sup_{e\in\mathcal E_\varepsilon(o)}|e|.}
\]

Then
\[
\boxed{
|\widehat\Phi|>\rho_\varepsilon(o)
\quad\Longrightarrow\quad
\operatorname{sgn}\widehat\Phi=\operatorname{sgn}\Phi(x).
}
\]

The exact directional acceptance conditions, for compact uncertainty sets, are
\[
\widehat\Phi+\inf\mathcal E_\varepsilon>0
\quad\text{or}\quad
\widehat\Phi+\sup\mathcal E_\varepsilon<0.
\]

Furthermore, a universally correct decision using only \(o\) exists precisely when
\[
\boxed{
\left|\{\operatorname{sgn}\Phi(y):y\in\mathcal U_\varepsilon(o)\}\right|=1.
}
\]

**Proof.** Every compatible exact value belongs to \(\widehat\Phi+\mathcal E_\varepsilon\). The symmetric enclosure follows from the definition of the supremum.

If two compatible instances have different signs, every decision depending exclusively on \(o\) returns the same answer on both and therefore fails on at least one. Conversely, a singleton sign set determines the answer. \(\square\)

This information-theoretic necessity is stronger than a conventional backward-error estimate.

### 2.1. Exact upstream error composition

Let \(F=B\circ A\), with exact intermediate state \(h=A(x)\), approximate state \(\widehat h=h+\delta h\), and approximate downstream operator \(\widehat B\).

Absorb the scalar decision functional into \(B\). Then
\[
\boxed{
\widehat B(\widehat h)-B(h)
=
[\widehat B(\widehat h)-B(\widehat h)]
+[B(\widehat h)-B(h)].
}
\]

For admissible upstream errors \(U\) and conditional downstream error sets \(E(u)\), the exact attainable error set is
\[
\mathcal E_{\rm total}
=\bigcup_{u\in U}\bigl(B(h+u)-B(h)+E(u)\bigr).
\]

Hence a certified radius satisfies
\[
\rho_{\rm total}
\le \sup_{u\in U}
\left(|B(h+u)-B(h)|+\sup_{e\in E(u)}|e|\right).
\]

For differentiable \(B\) on the relevant segments,
\[
\rho_{\rm total}
\le \rho_B+
\sup_{u\in U}\int_0^1|DB_{h+tu}[u]|\,dt.
\]

This remains valid for nonlinear upstream drift. Discontinuous routing requires a union over attainable routing branches.

### 2.2. The exact MoE obstruction

For router covectors \(w_i,w_j\), write \(d=w_i-w_j\) and \(\widehat d=d+\delta d\).

The pairwise routing error obeys
\[
\boxed{
\widehat d(\widehat h)-d(h)
=d(\delta h)+\delta d(\widehat h).
}
\]

Consequently,
\[
\rho_{ij}\le
\sup_{u\in U}|d(u)|
+\sup_{v\in W}|v(\widehat h)|
+\rho_{\rm arithmetic}.
\]

Restoring exact router weights eliminates the second term. The first survives unchanged.

This directly explains why V5's FP16 router intervention leaves substantial residual routing instability.

For a proposed top-\(k\) set \(S\), certified preservation requires
\[
\boxed{
\min_{i\in S,\ j\notin S}
\bigl(\widehat z_i-\widehat z_j-\rho_{ij}\bigr)>0.
}
\]

An observed logit margin without a certified upstream envelope is a statistical predictor. Its AUROC cannot establish worst-case sign stability.

### 2.3. Concrete specializations

For self-adjoint operators, the variational principle gives
\[
|\lambda_{\min}(\widehat H)-\lambda_{\min}(H)|
\le\|\widehat H-H\|_{\rm op}.
\]

For an oriented determinant, bilinearity gives
\[
\delta\Phi=
\omega(\delta u,v)+\omega(u,\delta v)+\omega(\delta u,\delta v).
\]

Arithmetic rounding contributes an additional implementation-dependent residual.

In particular, rounding one product before fused subtraction and rounding both products separately induce different error sets. Algebraic antisymmetry need not survive either evaluation graph.

For V2's Schur operator, the resolvent identity gives
\[
(A+E)^{-1}-A^{-1}=-(A+E)^{-1}EA^{-1}.
\]

When \(\|A^{-1}E\|<1\),
\[
\|(A+E)^{-1}-A^{-1}\|
\le\frac{\|A^{-1}\|^2\|E\|}{1-\|A^{-1}E\|}.
\]

The bound diverges approaching singularity. At exact singularity, the ordinary inverse is undefined.

## 3. The structural dichotomy under representation changes

Let \(G\) act on \(R\) by admissible representation transformations preserving the exact decision.

Allow relative invariance
\[
\Phi_{g r}=a(g,r)\Phi_r,\qquad a(g,r)>0.
\]

For \(\Phi_r\ne0\), define the optimal relative uncertainty
\[
\boxed{
\eta_*(r)=\inf_{g\in G}
\frac{\rho_\varepsilon(gr)}{|\Phi_{gr}|}.
}
\]

The following dichotomy is exact for the specified representation family and error model.

| Class | Criterion | Consequence |
|---|---|---|
| Conditioning-fixable | \(\eta_*<1\) | Some admissible representation has uncertainty smaller than the exact decision magnitude |
| Representation-limited | \(\eta_*\ge1\) | No admissible representation satisfies that relative-error certificate |

The operationally observable counterpart is
\[
\widehat\eta_*(r)=
\inf_{g\in G}\frac{\rho_\varepsilon(gr)}{|\widehat\Phi_{gr}|}.
\]

The fast symmetric guard succeeds somewhere precisely when \(\widehat\eta_*<1\), using the extended ratio \(+\infty\) for zero denominators.

**Important sharp distinction.** The exact-value ratio \(<1\) guarantees sign preservation. The stronger condition
\[
|\Phi|>2\rho
\]
guarantees acceptance by the observable symmetric guard for every admissible error. The factor \(2\) is sharp.

At \(\Phi=0\), relative conditioning is undefined. Positive relative invariance preserves the boundary exactly.

| Intervention | Mathematical status |
|---|---|
| Hankel equilibration | Invertible congruence preserves inertia |
| MC-FWHT | Orthogonal transformation of the centered subspace with separately preserved mean |
| De Groote gauge | Preserves the represented multiplication tensor |
| Compensated arithmetic | Changes the evaluation algorithm and its error set |
| Damping | Changes the exact operator and requires a separate bias analysis |
| Unrestricted mod-4 Farkas obstruction | Invariant infeasibility certificate for the entire orbit |

Compensated arithmetic belongs in an enlarged family of admissible implementations. It need not constitute a group action.

Support-preserving sign-liftability changes under De Groote gauge. Unrestricted liftability does not. The latter's obstruction is an exact algebraic impossibility, outside numerical conditioning altogether.

Thus the strongest universal statement separates **representation improvements, changes of mathematical objective, and information-theoretic impossibility**.

## 4. Optimal two-tier escalation

Let \(C_f\) be fast evaluation cost, \(C_g\) guard cost, and \(C_e\) incremental exact evaluation cost.

Define the ambiguity indicator
\[
A(o)=\mathbf1\!\left\{
|\{\operatorname{sgn}\Phi(y):y\in\mathcal U_\varepsilon(o)\}|>1
\right\}.
\]

Among universally correct two-tier policies with the same observations and available exact fallback,
\[
\boxed{
\mathbb E C_{\rm opt}
=C_f+C_g+\mathbb E[C_e A(o)].
}
\]

Necessity follows from indistinguishable opposite-sign instances. Sufficiency follows by escalating precisely the ambiguous records.

For a symmetric-radius guard, the implementable upper bound is
\[
\mathbb E C
=C_f+C_g+C_e\Pr(|\widehat\Phi|\le\rho).
\]

Against an always-exact implementation of cost \(C_X\), the adaptive method wins whenever
\[
\boxed{
\Pr(|\widehat\Phi|\le\rho)
<\frac{C_X-C_f-C_g}{C_e}.
}
\]

Under an explicitly probabilistic loss \(L\), the Bayes-optimal escalation condition becomes
\[
L\Pr(\text{error}\mid o)>C_e(o).
\]

V4 supplies empirical evidence for the certified regime. V5 currently supplies evidence for the probabilistic regime.

---

# II. Three new exact cross-pillar transfers

## Transfer 1 — V2 Schur elimination → V6 moving polynomial exclusion witnesses

**Hypothesis.** A parameter-dependent rational witness can exclude continuum boxes that defeat every frozen center witness of comparable construction cost.

Partition the moment form as
\[
M(t)=\begin{pmatrix}A(t)&b(t)\\b(t)^*&c(t)\end{pmatrix},
\qquad t=(E,m_2).
\]

At a rational box center \(t_0\) with \(A_0\succ0\), solve exactly
\[
q_0=A_0^{-1}b_0,\qquad
Dq_0[u]=A_0^{-1}(Db_0[u]-DA_0[u]q_0).
\]

Construct the affine polynomial witness
\[
q(t)=q_0+Dq_0[t-t_0],\qquad v(t)=(-q(t),1).
\]

Evaluate the exact polynomial
\[
Q(t)=c(t)-2\langle b(t),q(t)\rangle+\langle q(t),A(t)q(t)\rangle.
\]

The completing-square identity gives
\[
Q(t)=c-b^*A^{-1}b+
\|q(t)-A(t)^{-1}b(t)\|_{A(t)}^2.
\]

The frozen witness incurs \(O(\|t-t_0\|^2)\) excess. The affine witness incurs \(O(\|t-t_0\|^4)\) wherever the inverse is smooth.

**Exact implementation.** Clear denominators, map the box to the unit square, convert \(Q\) to tensor-product Bernstein coefficients, and reject whenever their maximum is negative.

The rejection certificate remains valid even if \(A(t)\) becomes singular elsewhere in the box, because direct polynomial negativity suffices.

**Kill gate:** Less than 25% additional excluded area at equal CPU time on a preregistered unresolved-box corpus.

**Matched null:** Frozen center witnesses and derivative-sign-reversed witnesses with identical polynomial degree and arithmetic budgets.

## Transfer 2 — V2/V6 quadratic forms → V5 correlated router TubeGuard

Model admissible score drift by an ellipsoid
\[
\mathcal U=\{Cu:\|u\|\le1\},
\]
where \(C\) is a rational linear operator.

For the score-difference covector \(d_{ij}=e_i^*-e_j^*\), the exact support radius is
\[
\boxed{\rho_{ij}^2=d_{ij}CC^*d_{ij}^*.}
\]

Thus the entire acceptance test uses rational comparisons:
\[
g_{ij}>0,\qquad g_{ij}^2>d_{ij}CC^*d_{ij}^*.
\]

Common-mode drift cancels identically because \(d_{ij}(\mathbf1)=0\).

Construct a centered rational drift Gram form from paired high-precision and quantized router observations. Calibrate its scale on an independent split.

This directly targets V5's upstream-drift obstruction while eliminating unnecessary common-mode uncertainty.

**Implementation:** Accumulate integer Gram entries from dyadic score differences, then evaluate \(G_{ii}+G_{jj}-2G_{ij}\) per candidate pair using checked integer arithmetic.

**Kill gate:** Less than 20% fewer escalations than the diagonal-only guard at matched held-out false-safe rate.

**Matched null:** Diagonal Gram form with independently calibrated scale and identical train/calibration/test partitions.

The geometric certificate is exact conditional on ellipsoid membership. Empirical calibration alone cannot guarantee future membership.

## Transfer 3 — V3 orbit obstructions + V8 falsification → V7 crest-gate impossibility

There is a concrete obstruction to any gate depending exclusively on permutation-invariant block statistics.

Let \(H\) be the normalized \(16\)-point Walsh transform and \(Q\) nearest E2M1 quantization at fixed unit scale.

Define
\[
L_0(x)=\|x-Qx\|^2,\qquad L_1(x)=\|Hx-Q(Hx)\|^2.
\]

Index the block by \(u\in\mathbb F_2^4\). Construct
\[
x(u)=4(-1)^{u_1+u_2u_3}\mathbf1_{u_4=0}+(-1)^{u_4},
\]
\[
y(u)=2(-1)^{u_1}+2(-1)^{u_2}+(-1)^{u_1+u_2}.
\]

Both have exactly the same multiset of entries:
\[
\{5^{\times4},(-3)^{\times4},(-1)^{\times8}\}.
\]

Consequently both have zero mean, maximum magnitude \(5\), and squared norm \(144\).

Yet direct Walsh evaluation gives

| Block | Plain loss | Walsh loss | Optimal branch |
|---|---:|---:|---|
| \(x\) | 4 | 0 | Transform |
| \(y\) | 4 | 8 | Bypass |

**Exact impossibility theorem.** Every permutation-invariant binary gate makes a suboptimal decision on at least one of these two blocks.

The minimum total regret over the pair is \(4\).

This obstruction applies even to gates observing every permutation-invariant moment of the block.

The following zero-float executable core reproduces the certificate in fewer than 40 Python lines.

```python
from itertools import product

U = list(product(range(2), repeat=4))
s = lambda n: 1 - 2 * (n & 1)

x = [4*s(a+b*c)*(d == 0)+s(d) for a,b,c,d in U]
y = [2*s(a)+2*s(b)+s(a+b) for a,b,c,d in U]

# All amplitudes represented in quarter units.
levels = [0, 2, 4, 6, 8, 12, 16, 24]

def loss(v):
    return sum(min((abs(t)-q)**2 for q in levels)
               for t in v)

def walsh4(v):
    return [sum(t*s(sum(a*b for a,b in zip(i,j)))
                for t,j in zip(v,U)) for i in U]

def scores(v):
    return loss([4*t for t in v]), loss(walsh4(v))

assert sorted(x) == sorted(y)
assert scores(x) == (64, 0)
assert scores(y) == (64, 128)
```

The ISO C11 translation requires only integer Walsh butterflies, an eight-element codebook, and integer squared distances. Both implementations fit comfortably within 150 combined lines.

**Next operator:** Replace the crest-only classifier with a one-bit branch decision obtained from the signed difference \(L_1-L_0\), retaining the same serialization overhead.

**Kill gate:** Under the actual NVFP4 scale-selection policy, less than 5% aggregate recoverable squared-error reduction over the existing gate.

**Matched null:** Random within-block permutations preserving every amplitude statistic, evaluated with identical scale and quantization policies.

The explicit witness proves the fixed-scale obstruction. Its prevalence under native adaptive scaling remains experimental.

---

# III. Ranked next-day experiments

## 1. V6 moving Schur witnesses — Highest scientific payoff per dollar

**Budget:** Local CPU, six core-hours, less than 64 MiB per worker, $0 cloud.

**Hypothesis:** First-order Schur witnesses substantially reduce exact continuum subdivision near the double-well frontier.

- Replay the 7,984-box corpus, retaining unresolved frontier boxes separately.
- Compare frozen, affine, and reversed-derivative witnesses at \(K=16,18,20\).
- Measure certified excluded area per CPU-second, coefficient growth, and surviving box count.
- Formalize the completing-square identity and polynomial negativity implication in Lean.

**Kill gate:** Reject if speedup is below \(1.25\times\), or any exclusion certificate fails independent exact replay.

**Matched null:** Equal-cost frozen witnesses and reversed derivatives.

## 2. V7 permutation obstruction and optimal one-bit gate — Highest hardware payoff

**Budget:** $9.06 Brev, at most three hours at $3.02/hour, plus two local CPU-hours.

**Hypothesis:** Walsh arrangement information recovers measurable quantization accuracy beyond the permutation-invariant crest gate.

- Exhaustively enumerate the \(16!/(4!4!8!)=900{,}900\) distinct permutations of the witness multiset.
- Evaluate fixed-scale and production E4M3-scale policies independently.
- Measure exact branch regret, then benchmark a fused branch-selection kernel.
- Inspect SASS, register pressure, spills, and DRAM utilization.

**Kill gate:** Reject production adoption if relative squared-error improvement is below 5%, latency overhead exceeds 3%, or metadata exceeds one bit per block.

**Matched null:** Existing crest gate and bypass-rate-matched random decisions, stratified by block type.

## 3. V5 correlated upstream router guard — Highest model-level upside

**Budget:** $24 HF GPU, with a hard spending cap, plus four local CPU-hours.

**Hypothesis:** Pairwise correlated drift envelopes reduce unnecessary router escalation while retaining sensitivity to upstream-induced swaps.

- Collect paired router scores across the 40-layer, 256-expert MoE using available model configurations.
- Separate fitting, calibration, and evaluation by prompt.
- Compare raw margin, diagonal uncertainty, full centered Gram uncertainty, and exact-router intervention.
- Report escalation versus missed-swap curves and downstream token disagreements.

**Kill gate:** Reject if escalation falls by less than 20% at matched held-out missed-swap rate, or improvement disappears under prompt-level resampling.

**Matched null:** Diagonal uncertainty and raw-margin thresholds calibrated on identical observations.

### Budget reconciliation

| Resource | Allocated | Reserve |
|---|---:|---:|
| HF GPU | $24.00 | ~$6.00 |
| Brev Blackwell | $9.06 | ~$3.34 |
| Local CPU | 12 core-hours | Remaining local capacity |
| **Cloud total** | **$33.06** | **~$9.34** |

**Central conclusion:** The strongest common research program is exact characterization of the uncertainty set, reduction of that set through admissible representation changes, and selective exact computation wherever the remaining observations cannot determine the decision.

The moving Schur witness and Walsh permutation obstruction supply concrete new mathematical results to pursue immediately. The correlated router guard tests whether the same certification geometry can resolve the remaining upstream-drift bottleneck.