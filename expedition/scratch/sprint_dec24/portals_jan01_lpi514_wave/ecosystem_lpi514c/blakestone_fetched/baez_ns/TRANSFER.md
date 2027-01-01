# Following the return through one comparison

[FreeContinuation.lean](FreeContinuation.lean) checks a nonlinear step in [S, Proposition 3.1](paper.pdf), part (a), after passing to the subsequence in the proof. It uses the ball contraction theorem in [GlobalBounds.lean](GlobalBounds.lean). The setup below is also a way to check why the next comparison can be made in the free-path distance without a uniform $L^4$ bound for the Stokes projection on moving domains.

## Stop the inputs, keep the whole output

Use unit viscosity. Fix the limiting regular trajectory $U_f$, the selected time $\theta=T_f-\lambda^2/2$, and the center $z=z_f$. Work on the full path space $X=C([0,1],L^4(\mathbb R^3))$, with zero extension of domain outputs. Stop both of the Duhamel **inputs** at $\theta$. The stress operator is

$$
 B_n(x,y)(t)=\int_0^{\min(t,\theta)} K_{D_n}(t-s)(x(s)\otimes y(s))\,ds.
$$

Use the same upper limit for the linear force response $p_n$. With $a(t)=e^{t\Delta} f$ and $r_n(t)=S_{D_n}(t)f_n-a(t)$ the equation to solve in $X$ is

$$
 u_n=a+r_n+p_n+B_n(u_n,u_n).
$$

Up to $\theta$ this is the original mild equation. After $\theta$ the semigroup law gives $u_n(\theta+s)=S_{D_n}(s)u_n(\theta)$. Likewise extend $U_f$ by free heat evolution after $\theta$, calling the extended path $U$. It is continuous and solves $U=a+B_\infty(U,U)$. The comparison will therefore control the whole next free path. This rearranges the two comparisons in the published proof into one.

## Analytical inputs to the Lean theorem

Fix $C$ bounding all the bilinear operators on $X$. Choose $\delta>0$ with $12 C\delta\le 1/2$. In the contradiction argument of S one may discard finitely many terms and relabel. Use observations $q_i$ given by evaluation at $0<t<1$ followed by multiplication by the indicator of any fixed ball. The target observation space is the same ambient $L^4$, with the restriction extended by zero.

| Input to `transfer` | Why it holds in S |
| --- | --- |
| The observations are linear contractions. | The path norm is a supremum, and restriction cannot increase the spatial norm. |
| Uniform bilinear bound and $\|r_n\|_X\le3\delta$ | The stress kernel costs $C'(t-s)^{-7/8}$, which is integrable. Use minimizing poses and heat contraction for the free term. |
| $q_i r_n\to0$ for each $i$ | Lemma 2.2 gives local convergence at positive times after weak extraction in $L^4$. |
| $B_n(v_n,v_n)$ has the same local vanishing property for uniformly bounded locally vanishing $v_n$. | For each fixed positive time the tensor is weakly null in $L^2$. Apply Lemma 2.1 at every strictly positive time gap, restrict to the observation ball and integrate by domination. |
| $p_n\to0$ and $B_n(U,U)\to U-a$ in $X$ | The force norms vanish. For the fixed stress, the integration argument after Lemma 2.1 applies to the stopped input, including after $\theta$. |
| Both mixed terms with $U$ tend to zero in $X$. | At each positive input time the mixed tensors vanish in $L^2$ by local convergence and the tail of $U$. The short-gap bound is uniform and the rest tends to zero by domination. |
| A linear reweighting $D$ makes the quadratic differences contractive on the prescribed ball. | Multiply by $e^{-Lt}$ on the full unit interval. Its inverse is bounded. With $M=\|U\|_X+7\delta$, the difference costs at most $2 C'M\int_0^\infty e^{-Ls}s^{-7/8}\,ds$ times the weighted difference. This coefficient is $O(M L^{-1/8})$. Choose $L$ after $U$ has been fixed. |

All of these inputs are written analysis. The formalization is abstract over Banach spaces and indexed bilinear maps.

## What Lean checks next

1. The quadratic difference estimate and a uniform approximation lemma allow passage from local convergence of each Picard iterate to local convergence of a fixed point.
2. The small equation $w_n=r_n+B_n(w_n,w_n)$ has a solution with $\|w_n\|_X\le6\delta$ and $q_i w_n\to0$ at every observation. The uniform error at iteration $k$ is at most $2^{-k}6\delta$.
3. The residual at $U+w_n$ equals the force response, the fixed-path error and the two mixed stresses. The term $B_n(w_n,w_n)$ cancels exactly. Its convergence in the global path norm is unnecessary.
4. In the weighted norm, the residual becomes small enough for a second contraction, producing a solution $u_n$ with $\|u_n-U\|_X\le7\delta$ for every sufficiently large $n$.
5. Let $Z$ extract and rescale the segment from $\theta$ to $\theta+\lambda^2$. The theorem `rescaled_return` uses the bounds $\|Zv-ZU\|\le\|v-U\|_X/20$ and $\|ZU-\mathrm{target}\|\le\delta/8$. These follow by taking $\lambda^{1/4}\le1/20$, using the uniform return, and taking the target to be the heat path of a minimizing pose. The next free path is within $\delta/2$ of that target, since $7/20+1/8=19/40<1/2$. The path norm before rescaling is also bounded by $\|U\|_X+7\delta$.

The original choice of $\lambda$ in S may always be decreased to satisfy this extra numerical inequality, before the subsequence is taken. The proof of local compactness, the construction of the limiting data and the conversion of a sequence of visits to loss of regularity for the PDE still require the manuscript. See also [StableReturns.lean](StableReturns.lean) for the separate abstract iteration argument.
