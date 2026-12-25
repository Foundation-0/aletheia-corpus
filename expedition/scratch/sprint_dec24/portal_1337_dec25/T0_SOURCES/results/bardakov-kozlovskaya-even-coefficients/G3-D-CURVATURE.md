# G3-D curvature at small radii

OpenAI Codex prepared this supplement to Atharvsinh Jadav’s proof during [review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105). It checks the projections and remainder used by `curv_W3_small_u_iv` in `analyst/certify_G3_D_full_iv.py`. Its calls use $`0\lt u\le U\le.30,\ 0\lt\tau\le t_b\lt3,\ h=`$ `ct_lo` $`{}\ge40`$. The proof below allows $`h\ge36`$. These inequalities apply to the small-radius helper, including the initial four cells in `harmonic_u_star_bracket_iv`. The later cells and the general D peak use the separate second-order integral estimate.

## Endpoint projections

Use the algebraic identities of `G3_A.md` with $`d=|D|=1,\ W=u,\ p=1/(cr_0),\ s=\tau u/\pi,\ x=s^2`$. The identities hold before the first hit for either sign of $`D`$. Here $`h\le c/r_0`$ and $`p\le 1/h`$. Keep its symbols $`y,a,z=s\rho+i b,\ m=|z|^2,\ K,J,V=K+i sJ,\ P,\ C_1,S_1,C_2,S_2`$, and let $`q`$ be the oriented displacement of the endpoint phase in turns. Normalize by $`H_*=\tau/(2\pi^2)`$. Then

```math
\begin{aligned}
-\Re\Psi''/H_*&=\frac{2u\rho}{m}-2qS_1
+\left(\frac{\pi^2}6-2\pi^2 q^2-\frac{\theta^2}2\right)
\frac{3\tau^2u}{2\pi^4}C_2+\Re R_3,
\\ |\Im\Psi''|/H_*&\le |\theta|\frac{\tau}{\pi^2}
\big(u|C_1|+3|q||S_2|\big)+|R_3|,
\qquad |R_3|=\frac{|\int M_E W_3|}{H_*}.
\end{aligned}
```

Write $`\Delta=`$ `Del0`, $`E=`$ `te_hi` and $`R=`$ `r_re0`. By `G3-NEAR-POLES.md` the drift is at most $`\Delta`$ throughout this interval, as $`12.2U^2\lt2`$. Thus

```math
 |b-1|\le\Delta,\quad |q-(1/2-u)|\le u\Delta,\quad 0\le q\le1/2,\quad
 B=1-\Delta\le |z|,\quad R\le\rho\le E.
```

For transparent uniform comparisons put $`l=1/h\le1/36`$. We have $`\Delta\le.0065\,t_b^2/h\le.0585 l`$. In `make_params` the lower bound on $`c`$ equals $`h`$ in these calls. The geometric angle bound $`A`$ from `box_geom` is at most $`.478l`$ by $`\kappa_{\max}\le3l`$. Substituting in the definitions, using $`\cos t\ge1-t^2/2`$ and $`\mathop{\mathrm{sinc}} t\ge1-t^2/6`$, gives

```math
E\le1+.230l^2,\qquad 1-R\le.150l^2,\qquad
B^{-j}\le1+.060j l\quad(1\le j\le6).
```

For the bound on $`R`$ the three losses from `te_lo`, the sinc, and the reciprocal denominator are at most $`.008l^2,.011l^2,.129l^2`$, respectively. The last inequality for $`B`$ follows by the mean value theorem.

The projection identities give $`s\lt.30,\ |K|\le.751l,\ |J|\le.502l^2,\ |P|\le E`$ and $`|\Im P|\le sP_I`$ with $`P_I=1.504l`$. For $`J`$ use $`a/\kappa\le1/(4\pi S^2)`$ with $`S=\mathop{\mathrm{sinc}} A`$. To compare with $`z_0=s+i`$ and $`S_{10}=(3s^2-1)/(1+s^2)^3`$, observe that

```math
|P-1|\le .49l^2+1.504s l\le .466l,\qquad
|z-z_0|\le s(E-R)+\Delta\le.062l.
```

Indeed $`\Re P=\rho(t\cot t-2xJ)`$ with $`t=2au\le.144l`$ and $`1-t\cot t\le t^2/2`$. On the segment from $`z`$ to $`z_0`$ the modulus is at least $`B`$, so $`|S_1-S_{10}|\le .466l B^{-3}+.186l B^{-4}\le.67l`$ by comparing $`P/\bar z^3`$ with $`1/\bar z_0^3`$. Differentiating $`\rho/(s^2\rho^2+b^2)`$ in each real argument now bounds the total error in the first two real terms, relative to $`2u/(1+s^2)-(1-2u)S_{10}`$, by

```math
2u\left((E-R)B^{-2}+2E\Delta B^{-3}\right)+.67l+2u\Delta \lt l .
```

For the other projections use $`|\Re z^j|\le j s\rho |z|^{j-1}`$ for odd $`j`$, and the analogous imaginary-part bound for even $`j`$, obtained by comparing the powers of $`z`$ and $`-\bar z`$. Expanding $`P/\bar z^3`$ and $`P^2/\bar z^5-(2i/3)VP/\bar z^4`$ gives

```math
\begin{aligned}
|C_1|&\le3E^2 B^{-4}+P_I B^{-3}\le3(1+.77l),
\\ |C_2|&\le5E^3 B^{-6}+2EP_I B^{-5}
\\ &\qquad+\frac23\left[(|J|E+|K|P_I)B^{-4}+4|K|E^2 B^{-5}\right]
\le5(1+1.42l),
\\ |S_2|&\le E^2 B^{-5}+\tfrac23(|K|+s|J|)E B^{-4}\le 1+.84l .
\end{aligned}
```

For $`C_2`$ separate $`i sJ`$ from $`K`$ before expanding the latter term. Each final decimal bound follows by inserting the displayed bounds, dividing the excess over the constant term by $`l`$ and evaluating the resulting polynomial with nonnegative coefficients at $`1/36`$.

In `cert_B1_B2_pert_D1`, $`l/2\le`$ `ep_P` $`{}\lt.05`$ and $`0\le`$ `ep_dz` $`{}\lt.05`$ by direct substitution. Thus `rel_B1` is at least $`l`$ and `mult_B2` at least $`1+2l`$, from the inverse square and fourth power. The script's `err_HB1`, `ReB2` and `K3` therefore cover all these **projected** errors, including as $`u\to0`$.

For $`|\theta|`$ below the hit, $`|2\pi q\pm\theta|\le\pi`$, so the absolute quadratic factor multiplying $`C_2`$ is at most $`\pi^2/3`$. This proves the buffer estimate for the whole pre-hit interval even if the hit exceeds $`2\pi u`$. When $`|\theta|\le f\pi u`$ with $`f\le1.5`$, use the smaller upper bound $`\pi(1-(2-f)u+2\Delta)`$ on both arguments. Bounding their mean square gives precisely `pos_f` and `f_hi` in the code.

## Remainder

For the integration variable $`v`$, use $`Q`$ and $`T`$ of `G3_A.md` and put $`\gamma=a/(1-y)`$. The three kernel terms give

```math
|W_3|\le
\frac{15(2\tau E)^3}{Q^6}+
\frac{40(2\tau E)^2\gamma}{Q^5}+
\frac{48\tau E\gamma^2}{Q^4}.
```

The same geometric estimates as in that note give $`|W_3|\le120 C_j\tau^3/Q^6`$, where $`C_j`$ is `CW3_free_D1` and $`Q^2\ge4(\mu_j\tau^2 v^2+\pi^2B^2)`$. Inside $`|v|\le U`$ use `mob_in` for $`\mu_j`$ and $`|M_E|\le\pi^2/6`$. Outside up to $`T=.05`$ use `mob_out` and

```math
 |M_E|\le \mathop{\mathrm{Li}}_2\left(e^{-c_5\tau(v^2-U^2)}\right).
```

Both envelopes decrease with $`|v|`$. The two sides and the normalization give the prefactor $`2\cdot120\cdot2\pi^2\tau^2/4^3=(15/2)\pi^2\tau^2`$. Taking the larger $`\tau`$ in this prefactor and the smaller in the envelopes justifies the rectangles and Gaussian tail in `exact_R3_W3_D1`. The polynomial `li2_pos_ub` bounds all terms from degree four by replacing $`r^m`$ with $`r^4`$.

For $`T\gt.05`$, the exact modulus identity gives $`Q^2\ge(2\pi cr_0)^2 H(1+H)T`$ with $`H=p_0/r_0\ge1`$. Hence $`\tau/Q\le\kappa/(2\pi\sqrt{.05})`$, covered by `Q_T5`, and $`\gamma\le`$ `thc_1ms`. The three kernel terms now give $`|W_3|\le`$ `C_W3_T5` $`{}\cdot\tau/Q^4`$. Using $`Q\ge2\pi B`$ and the integrated envelope $`(\pi^2/6)`$ `far_r5` gives `far_R3` exactly.

## Harmonicity and the prefix integral

The initial derivative is given in `G3-VALLEY.md`. In a radius cell $`[v_a,v_b]`$, integrate $`g_1'(\ell)=-V_{\theta\theta}(\ell,0)`$ using

```math
R t_a(v_b^2-v_a^2)\le\ell(v_b)-\ell(v_a)\le E t_b(v_b^2-v_a^2).
```

All curvature bounds used in the bracket are positive. A first possible crossing is bounded below by inverting the upper accumulated gain in $`v^2`$, and a guaranteed crossing is bounded above by inverting the lower accumulated gain. Taking the hull over the $`\tau`$ slices covers every saddle used in `find_ivt_bracket`. Any subsequent tightening uses evaluated signs. The existence argument needs only continuity and opposite signs at the final endpoints.

For the general D peak `_eval_peak_curv_single_iv` bounds $`|\Im\Psi''(t)|\le M_j t`$ on the cell with right endpoint $`t_b'`$. Indeed the logarithm differences from zero are integrated using $`|z/(1+z)|`$ or its reciprocal-variable counterpart with the **entire** phase range $`[0,t_b']`$ in the angular distance checks. On a straddling spatial cell `delta_fin_iv` already encloses the endpoint phases at all radii in that cell. Both signs are included in `ap` and `am`. The boundary term is linear in $`t`$ by reflection. Consequently on a time step $`[a,b]`$ the imaginary slope increment costs at most $`M_j(b^2-a^2)/2`$ and the correction to the linear extrapolation costs at most $`M_j((b^3-a^3)/6-a^2(b-a)/2)`$. These are the two recurrences in `certify_G3D_box`.
