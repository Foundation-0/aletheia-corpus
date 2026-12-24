# P675 × LPI-15 / Foundation-0/bi0
Finite stationary cuts only. No time-dependent crossing or infinite-volume claim.
Write b_i=λ_i, d_i=μ_{i+1}, w_0=1, w_{i+1}=w_i b_i/d_i, Z=Σw_i. Detailed balance gives π=w/Z.
## Current and order
For the path closed by N→0 at γ and 0→N at δ, each interior node equates adjacent currents.
Endpoint balance gives J=γp_N−δp_0=b_i p_i−d_i p_{i+1}, hence p_{i+1}=(b_i/d_i)p_i−J/d_i.
Thus every local ratio is strictly smaller for J>0 and strictly larger for J<0.
Set S_i=Σ_{l<i}1/(d_l w_{l+1}), H=Σw_i S_i. Telescoping gives p_i/w_i=p_0−J S_i=(1+JH)/Z−J S_i.
Substitution gives J=(γw_N−δ)/(Z+γw_N(Z S_N−H)+δH), with the sign of γ∏b−δ∏d.
At fixed δ, J increases strictly with γ by cross multiplication (numerator factor w_N Z(1+δS_N)). At fixed γ it decreases with δ.
For i<k≤j, p_i w_j−p_j w_i=J w_i w_j(S_j−S_i). Sum across the cut to get Z(π[X≥k]−p[X≥k]).
This proves strict tail ordering for every 1≤k≤N. Reverse drive need not cross an arbitrarily loose upper bound.
## Rational cuts
For i≥m bound b_i/d_i by α/(i+1) or r<1. Let E(i,j)=α^(j−i)i!/j! or r^(j−i), respectively.
Use U_j=p_j below m. Above and including m, U_j=p_m E(m,j)−J Σ_{m≤i<j} E(i+1,j)/d_i.
Induction gives p_j≤U_j by replacing the ratio on positive p_j and propagating with nonnegative factors.
With P=Σ_{j<k}p_j and B=Σ_{j≥k}U_j, monotonicity of x/(P+x) gives p_k/(P+p_k)≤Pr[X≥k]≤B/(P+B).
At equilibrium use J=0 and unnormalized w instead of p in this fraction. The lower cut uses one known tail term.
For normalized p, z^j≥z^k on the tail gives the additional Chernoff bound min(1, Σ U_j z^j/z^k), minimized over integer z=1,…,2N+1.
## Witnesses and verification
Unit births, deaths (1,2), k=2 give equilibrium 1/5, unit reset 1/8 and unit pump 1/3. The equilibrium Poisson cut is exact.
For births (2,1,1,1), deaths (1,3,4,3), m=1 and r=1/2, the unit pump gives 19/232 > 3/49 > 1/70 at k=4 (pump, cut, equilibrium).
Unit reversible path 0–1–2–3 plus 2→0 at 2 and 1→3 at 1 gives p=(7,3,2,5)/17 and currents (4,1,−3)/17. Global ordering fails.
Python checks 5 chains × 8 drives plus the competing cycles by directed tree enumeration, independent generator residuals and Gauss–Jordan elimination.
Lean clears denominators and proves generic current and tail comparisons plus concrete ring and competing-cycle identities. Python checks the explicit envelope formulas.
