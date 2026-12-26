# Complex reflectors, impulse trains and product spheres

Three self-contained pieces of elementary mathematics, proved in Lean 4:

1. rank-one unitary reflectors $H(u,\beta)=I-\beta uu^*$ and the compact WY form of their products;
2. the steady-state amplitude of a damped complex recurrence driven by a periodic impulse train;
3. the crest factor and the uniform-grid rounding error of points on a product of spheres.

## Main theorems

Short proofs are in [PROOFS.md](PROOFS.md).

| Statement | Lean name |
| :--- | :--- |
| For $u\ne0$: $H(u,\beta)$ is unitary iff $\beta+\bar\beta=\lvert\beta\rvert^2\lVert u\rVert^2$; for unit $u$ iff $\lvert1-\beta\rvert=1$ iff $\beta=1-e^{i\theta}$ | `householder_unitary_iff`, `householder_unitary_iff_norm`, `householder_unitary_iff_phase` |
| $\det H(u,\beta)=1-\beta\lVert u\rVert^2$ | `det_householder` |
| $Hu=(1-\beta)u$ and $H$ fixes $u^\perp$ | `householder_eigen_action`, `spectrum_householder` |
| Over $\mathbb R$ only $\beta=2$ is nontrivial and $H^2=I$; over $\mathbb C$ the phases form a circle group | `householder_real_obstruction`, `householder_phase_mul`, `phaseHom_embedding` |
| $H(u_1,\beta_1)\cdots H(u_r,\beta_r)=I-UTU^*$, with $T$ upper triangular and given by the recurrence | `householder_product_wy`, `wyT_succ`, `wyT_upper_triangular` |
| $T+T^*=T^*(U^*U)T=T(U^*U)T^*$ if all factors are unitary and all $u_j\ne0$ | `householder_wy_orthogonality` |
| $\sum_j\langle k_j,q\rangle v_j=(\sum_jv_jk_j^*)q$; the right side is cheaper iff $d(m+n)<2mn$ | `ket_bra_reassociation`, `ket_bra_operation_counts`, `ket_bra_crossover` |
| $\lVert z_T\rVert\le\lVert\alpha\rVert/(1-e^{-\gamma})$ for every binary input | `oscillator_closed_form`, `oscillator_bibo_bound` |
| Steady amplitude $\lVert\alpha\rVert/\lvert1-e^{-\gamma P}e^{i\omega P}\rvert$ | `periodic_impulse_amplitude` |
| For $\omega=0$ the amplitude is strictly decreasing in $P$ | `real_limit_monotone_obstruction` |
| For $\omega=2\pi/(2h)$: $A(2h)/A(h)=1/(1-e^{-\gamma h})>1$, for all $\gamma>0$ and $h\ge1$ | `resonant_period_selectivity` |
| Crest factor at most $\sqrt k$ on $(S^{k-1})^m$ and $\sqrt{mk}$ on $S^{mk-1}$, both attained | `product_sphere_crest_bound`, `crest_ceiling_reduction`, `bloch_crest_bound` |
| Rounding to step $1/L$: relative squared error at most $k/(4L^2)$, for any number of blocks | `sphere_uniform_grid_error` |

**Order convention.** The first reflector is leftmost and each new one multiplies on the right. The new column of $T$ is $-\beta_{k+1}T_kU_k^*u_{k+1}$.

## Scope

- **The identity for $T$ needs $u_j\ne0$.** A zero vector gives a unitary factor for every $\beta$, and the identity then fails (`wy_orthogonality_fails_at_zero`).
- **The real spectrum is $\{-1,1\}$ only in dimension at least two.** In dimension one it is $\{-1\}$.
- **Resonance beats the half-period, not always every period.** With $P^*=6$ and $e^{-\gamma}=1/2$, period $1$ gives a larger amplitude than period $6$ (`resonance_not_global_max`). The resonant period is the unique maximum if $P^*\in\{2,3,4\}$ or $1-e^{-\gamma P^*}<\sin(2\pi/P^*)$ (`resonant_global_max`).
- **The obstruction is about a positive multiplier, not a real one.** With $\omega=\pi$ the multiplier is real and negative, and period $2$ is best. No real multiplier of either sign prefers a period of $3$ or more (`real_multiplier_obstruction`).
- **$3/64516$ is slightly larger than $4.65\cdot10^{-5}$**, by about $9.3\cdot10^{-11}$. The rounding error on $S^2$ at $L=127$ is nevertheless below $4.65\cdot10^{-5}$, because three odd squares never add up to $4L^2$ (`bloch_grid_error_127`).
- **Operation counts are multiply-adds of schoolbook matrix products.** Nothing was timed.
- **The mathematics is classical.** No literature search for earlier formalizations was done.

## Reproduce

Lean `v4.36.0` with Mathlib `v4.36.0`, and Python 3.11+ (standard library only).

```bash
lake exe cache get && lake build                       # warnings are errors
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

# kernel replay; use one process per module
for m in Reflector CompactWY KetBra Oscillator Selectivity CrestFactor GridRounding; do
  lake env leanchecker HouseholderEscapement.$m || echo "FAILED $m"
done

python3 -I -B verify_oracle.py --json | diff certificate.json -
python3 -I -O -B verify_oracle.py --json | diff certificate.json -
python3 -I -B -W error verify_oracle.py --json | diff certificate.json -
sha256sum -c SHA256SUMS
```

`VerifyAxioms.lean` prints the axioms of the 58 headline theorems, then checks every declaration in the package and fails if any depends on something other than `propext`, `Classical.choice` and `Quot.sound`.

`verify_oracle.py` tests the same statements independently in exact arithmetic over $\mathbb Q$, $\mathbb Q(i)$ and cyclotomic fields (seeds 1, 2, 3; 2871 checks each; a few seconds). It replaces $e^{-\gamma}$ by a rational number in $(0,1)$ and compares squared norms.
