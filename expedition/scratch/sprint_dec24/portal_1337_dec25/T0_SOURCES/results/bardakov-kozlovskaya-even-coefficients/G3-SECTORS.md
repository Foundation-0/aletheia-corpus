# Finite sector identity and far poles in G3

OpenAI Codex prepared this correction during [review of PR #1105](https://github.com/1337isnot1337/solved-conjectures/pull/1105#pullrequestreview-6426432039). It uses Atharvsinh Jadav’s notation. See the [review record](REVIEW.md) for the scope of the checks.

This replaces the zero-constant and shifted-line arguments in G3.3. It gives an exact identity in each sector, including the real normalization, and a uniform bound for the omitted poles. The estimates of the poles **inside** the strip and the subsequent box inequalities are separate.

## Variables and sector centers

Use the interior indices and hypotheses of G3. Locally write $`r=r_0,\ p=p_0,\ d=\tilde c=c/r`$ (so $`d`$ here denotes the spacing parameter), and assume

```math
\gcd(p,r)=1,\quad D=rj-cp\ne0,\quad d\ge10D^2,\quad r\kappa\le.45,\quad
r^3c\kappa^2\le60,\quad c\kappa^2\lt42,\quad d\tau^2\ge40D^4,\qquad \tau=cr\kappa.
```

Put $`\alpha=c\pi/n,\ \beta=j\pi/n,\ A=\alpha+\beta,\ X=\sin\beta,\ Y=\sin A,\ s=X/Y,\ \rho=\sin\alpha/Y,\ \kappa=2\pi XY/\sin\alpha,\ L=n/(2c)`$. Thus $`0\lt\alpha\lt\beta\lt\pi/2,\ A\le2\pi/3`$. Since $`\sin A\le.45/(2\pi)`$, we have $`A\lt.072`$ and $`1/2\lt s\lt1`$.

Parameterize the roots by the integers $`t=c(u+1/2)`$ in $`(a,b]=((c-n)/2,(c+n)/2]`$. Then $`v=e^{2i\alpha u}`$ and

```math
a_t=(-1)^j\left(\frac{\rho}{1-sv}\right)^n,\qquad
U=\prod_{t=1}^{c-1}a_t^{-1}.
```

Indeed $`1-se^{\pm i\alpha}=\rho e^{\mp i\beta}`$, so $`a_0=a_c=1`$. The small roots are precisely $`1\le t\le c-1`$, and reflection $`t\mapsto c-t`$ gives $`U/|U|=(-1)^{j(c-1)}`$.

For $`0\le\nu\lt r,\ -\pi\le\theta\le\pi`$ use

```math
z_\nu=(-1)^j w_\nu=\lambda\exp\!\left(i\frac{(2\nu+1)\pi+\theta}{r}\right),\qquad
\Lambda=\lambda^r,\quad W=\Lambda e^{i\theta},\quad z_\nu^r=-W.
```

The centers $`\psi_\nu=\arg w_\nu|_{\theta=0}`$ therefore obey $`r\psi_\nu\equiv(1-jr)\pi\pmod{2\pi}`$. For example, at $`(n,c,j,r,p)=(1300,10,11,1,1),\ \lambda=1,\ \theta=0`$ the choice $`\psi_0=(j\bmod2)\pi/r`$ would give $`w=-1,\ z_0=1`$ and a zero boundary factor even though $`1+W=2`$. The centers above give $`w=1,\ z_0=-1`$ and $`B^{\mathrm{pure}}=4`$.

Since $`Z=z_\nu^{-1}`$, the two boundary roots contribute $`B^{\mathrm{pure}}=-z_\nu^{-1}(1-z_\nu)^2`$ and each small root contributes $`-a_t^{-1}z_\nu^{-1}(1-a_tz_\nu)`$. Consequently

```math
F_\nu=F_{\mathrm{pure}}(w_\nu)=(-1)^c U z_\nu^{-c}\prod_{a\lt t\le b}(1-a_tz_\nu),\qquad
\prod_{\nu=0}^{r-1}F_\nu=U^r W^{-c}\prod_{a\lt t\le b}(1+Wa_t^r).
```

Here the second equality follows from $`\prod_\nu z_\nu=(-1)^r W`$. For the integral we need the first equality sector by sector.

## Continuous logarithms and windings

Take $`0\lt u_0\le.52`$ and set

```math
\zeta=rn\log\left(\frac{\rho}{1-sv}\right)+i\pi rj-2\pi i p t,\quad
\chi=\Im\zeta,\quad \log\Lambda=-\Re\zeta(u_0),\quad
y=z_\nu e^{\zeta/r},\quad z=We^\zeta=-y^r,\quad \omega=e^{2\pi i/r}.
```

The logarithm defining $`\zeta`$ is principal on the real interval. We have $`\chi(-u)=2\pi D-\chi(u)`$ and $`|y|\gt1`$ precisely on $`|u|\lt u_0`$. Exclude for now the finitely many angles with $`\chi(\pm u_0)+\theta\equiv\pi\pmod{2\pi}`$. Write $`\mathrm{Log}`$ for the principal logarithm. Use the following determination of the continuum potential, ignoring point values at the cuts,

```math
\begin{aligned}
H(u)&=
\begin{cases}
\mathrm{Log}(1+z), & |u|\gt u_0,
\\ \log|z|+i(\chi+\theta-2\pi D\,\mathbf 1_{u\gt0})+\mathrm{Log}(1+z^{-1}),& |u|\lt u_0,
\end{cases}
\\ \Psi&=-\log\Lambda-i\theta+\int_{-L}^L H(u)\,du .
\end{aligned}
```

Thus $`\Psi(-\theta)=\overline{\Psi(\theta)}`$. On the peak specified below there is no jump at either moving cut. The jump at zero is fixed, so this branch also gives the local holomorphic dependence on $`\log\Lambda+i\theta`$ used in G3.2.

For $`0\le m\lt r`$, let $`f_m`$ be the continuous logarithm of $`1-y\omega^{pm}`$ starting with the principal value at $`-L`$. At integers $`t\equiv m\bmod r`$ the argument of this logarithm is $`1-a_tz_\nu`$. Put

```math
N_\pm=\left\lfloor\frac{\chi(\pm u_0)+\theta+\pi}{2\pi}\right\rfloor,\quad
K_m^\pm=\left\lfloor\frac{\nu+pm+N_\pm}{r}\right\rfloor,\quad
q_m=K_m^+-K_m^-,\quad Q=\sum_m q_m,\quad M=\sum_m m q_m.
```

With $`\delta_m=(\chi+\theta+\pi+2\pi\nu+2\pi pm)/r`$, the inside expression for $`f_m`$ is

```math
\log |y|+i(\delta_m-\pi-2\pi K_m^-)+
\mathrm{Log}\big(1-(y\omega^{pm})^{-1}\big).
```

Indeed at either crossing $`\lfloor\delta_m/(2\pi)\rfloor=K_m^\pm`$ and
$`\mathrm{Log}(1-e^{i\delta})-\mathrm{Log}(1-e^{-i\delta})=i(\delta-\pi-2\pi\lfloor\delta/(2\pi)\rfloor)`$ for $`\delta\notin2\pi\mathbb Z`$. Hence on the right exterior the logarithm is principal plus $`2\pi i q_m`$. The residues $`pm\bmod r`$ are a permutation, so $`\sum_m K_m^\pm=N_\pm+\nu+(p-1)(r-1)/2`$ and $`Q=N_+-N_-`$. Summing the residual principal logarithms by their convergent series gives

```math
\frac{\sum_m f_m-H}{2\pi i}=
\begin{cases}
0,&u\lt-u_0,
\\ D\,\mathbf1_{u\gt0}-N_-,& |u|\lt u_0,
\\ Q,&u\gt u_0 .
\end{cases}
```

Its integral is $`QL+u_0(D-N_--N_+)`$.

## Exact sector formula

Use the right-continuous sawtooth $`b_m=\{(t-m)/r\}-1/2`$. It has derivative $`d`$ between jumps of size $`-1`$. Integration by parts on the half-open sampling interval gives

```math
\sum_{\substack{a\lt t\le b\\t\equiv m\bmod r}}
 f_m(t/c-1/2)=d\int_{-L}^L f_m\,du+\int_{-L}^L b_m f_m'\,du-[b_m f_m]_{-L}^L .
```

Because $`y(L)=y(-L)\omega^{-pn}`$ and $`b_m(L)=b_{m-n}(-L)`$ with indices modulo $`r`$, the summed endpoint contribution is
$`-2\pi i\sum_m b_m(L)q_m\equiv-2\pi i Q(b/r-1/2)+2\pi iM/r\pmod{2\pi i}`$.
Combining this with the integral and prefactor above gives the exact equality

```math
\begin{aligned}
F_\nu &= |U|\exp\!\big(d\Psi + E_\nu+i\pi\Gamma_\nu\big),\qquad
E_\nu=\sum_m\int_{-L}^{L} b_m f_m'\,du,
\\ \Gamma_\nu&=c+j(c-1)+Q-d(2\nu+1+Q)+\frac{2M}{r}
     +2d u_0(D-N_--N_+).
\end{aligned}
```

On the peak $`|\chi(-u_0)|+|\theta|\lt\pi`$, we have $`N_-=0,\ N_+=D,\ Q=D`$. In that case $`\Gamma_\nu`$ is an even integer. To see this, each unit step from $`h-1`$ to $`h`$ in the floor sums defining $`K_m`$ adds the unique index with $`\nu+pm\equiv-h\bmod r`$ to the weighted sum. Taking signed steps from $`0`$ to $`D`$ gives $`pM\equiv-D\nu-D(D+1)/2\pmod r`$. Using $`cp=rj-D`$ yields

```math
pr\Gamma_\nu\equiv r\big[p(c+j(c-1)+D)-j(2\nu+1+D)\big]\pmod{2r}.
```

The bracket has parity $`j(p+1)(r+1)\equiv0\pmod2`$ since $`p,r`$ are coprime. For odd $`p`$, cancel $`p`$ modulo $`2r`$. For even $`p`$, $`r`$ is odd, $`r\mid r\Gamma_\nu`$, and $`r\Gamma_\nu\equiv(j-D)(c-1)\equiv0\pmod2`$. This proves the cancellation in both cases.

Thus the zero extra phase applies to $`F_\nu/|U|`$ on this peak. In checking a peak width, one must use the **unwrapped** $`\chi(-u_0)`$. Away from it retain $`\Gamma_\nu`$ or use only $`|F_\nu|`$. The positive constant $`|U|`$ and the change of variable $`d\phi=d\theta/r`$ cancel in the ratio of the real integral to the absolute integral. At a hit angle take limits of the exponentiated identity by continuity of $`F_\nu`$. These finitely many angles do not affect either integral.

## All Fourier modes by residues

For $`k\ne0`$ let $`1\le\mu=\mu(k)\le r`$ be determined by $`p\mu\equiv k\bmod r`$. The Fourier series of the sawtooth converges in $`L^2`$, which suffices since the $`f_m'`$ are smooth. Using $`f_m'=-\zeta' y\omega^{pm}/(r(1-y\omega^{pm}))`$ gives

```math
E_\nu=\sum_{k\ne0}\frac{1}{2\pi i k}
\int_{-L}^{L} e^{2\pi i k d(u+1/2)}\zeta'(u)\frac{y^{\mu}}{1-y^r}\,du .
```

Indeed the sum over $`m`$ keeps only powers congruent to $`\mu`$ in the geometric series for $`|y|\lt1`$, and the identity extends as a rational function of $`y`$. The sector phase is already in $`y`$.

Under $`v=e^{2i\alpha u}`$ each differential is rational and the path traverses the unit circle once counterclockwise. We have

```math
\begin{aligned}
y^r&=(-1)^{D+1} W\rho^{nr}v^{-np}(1-sv)^{-nr},\qquad
d\zeta=-np\,\frac{dv}{v}+nr\,\frac{s\,dv}{1-sv},
\\ e^{2\pi i k d(u+1/2)} y^\mu
 &=\mathrm{const}\cdot v^{n(k-p\mu)/r}(1-sv)^{-n\mu}.
\end{aligned}
```

For each distinct root $`v_*`$ of

```math
P(v)=v^{np}(1-sv)^{nr}+(-1)^D W\rho^{nr}
```

let $`m_*`$ be its multiplicity, choose any lift $`u_*`$ with $`e^{2i\alpha u_*}=v_*`$, and set

```math
\Omega_* = e^{2\pi i d(u_*+1/2)} y(u_*)^{p^*},\qquad
pp^*\equiv1\pmod r,\qquad
\sigma_*=\mathrm{sign}(\Im u_*).
```

Here $`p^*=0`$ is allowed if $`r=1`$. Use the single-valued expression $`e^{\zeta/r}=(\rho/(1-sv))^n e^{i\pi j-2\pi i p t/r}`$ on the lift. Since $`y(u_*)^r=1`$, changing the inverse or shifting the lift by $`2L`$ leaves $`\Omega_*`$ unchanged. Its modulus is $`e^{-2\pi d\Im u_*}=|v_*|^{n/r}`$. The residue of the differential at $`v_*`$ is $`-m_*\Omega_*^k`$, by logarithmic differentiation of $`1-y^r`$.

For $`k\gt0`$ use the interior residues. At zero, apart from the differential $`d\zeta`$, the order is $`n(k+p(r-\mu))/r\gt0`$. For $`k\lt0`$ use minus the exterior residues. The power of $`v`$ at infinity is $`n(k-(p+r)\mu)/r\lt0`$ apart from $`d\zeta`$, so the residue there vanishes. At $`v=1/s`$ the quotient $`y^\mu/(1-y^r)`$ vanishes unless $`\mu=r`$, when its limit is $`-1`$. This last case is $`k=-r\ell`$, $`\ell\ge1`$, and contributes residue $`nr(-1)^{c\ell}s^{n\ell}`$.

Summing yields the exact finite formula

```math
\boxed{\displaystyle
E_\nu=\sum_{P(v_*)=0} m_*\,\mathrm{Log}(1-\Omega_*^{\sigma_*})
      - n\,\mathrm{Log}\!\left(1-(-1)^c s^n\right).}
```

There are finitely many roots, none on the unit circle at the angles considered, and all logarithmic series here converge absolutely. This method requires neither a pole-free line at a prescribed height nor a separate negative-binomial estimate.

## Uniform remainder beyond the strip

Keep the terms with $`|\Im u_*|\lt r/2`$. The sum of the absolute values of the other terms, **including** the last correction, is less than $`1.4\cdot10^{-11}`$. The proof follows.

Write $`B=\log(1/s)/(2\alpha)`$ for the height of $`1/s`$ in absolute value and $`S=\sin A/A`$. We have $`S\gt.999,\ \cos A\gt.997`$. Integrating $`\cot x`$ over $`[\beta,A]`$ and using $`\kappa\ge2\pi S^2 A\beta/\alpha`$ gives

```math
\frac{\cot A}{2}\le B\le\frac{1}{2\beta},\qquad
1\lt\frac{\beta}{\alpha}\le\frac{\kappa B}{\pi S^2\cos A}\lt.1441 B/r.
```

In particular $`B\gt6.9r`$. From $`n=\pi c(1+\beta/\alpha)/A`$, $`1/A\le 2B/\cos A`$, and $`p+r\le r(1+\beta/\alpha)+|D|/c`$, we get $`n\le 2dB^2,\ p+r\lt B/2,\ \deg P\lt dB^3`$. Also

```math
\frac{\tau}{rn}=\frac{\alpha\kappa}{\pi}\lt.0052,\qquad
\frac{\tau B^2}{rn}\le 1/S,\qquad
rc\kappa^2\le42 .
```

The second follows from $`A\le2\beta`$ and $`\sin\alpha\ge S\alpha`$, the third from the two bounds on $`c\kappa^2`$ according as $`r=1`$ or $`r\ge2`$.

For a uniform count of roots near the real axis, first note that

```math
\begin{aligned}
|\zeta'(0)|&\le 2\pi|D|+2\pi rc(\beta/\alpha)(\sec A-1)
 \le 2\pi|D|+.081rc\kappa^2\le10|D|,
\\ .99&\le \frac{|\zeta''(0)|}{2\tau}=\frac{\alpha\sin\alpha}{(Y-X)^2}\le1.01 .
\end{aligned}
```

Indeed $`X/\beta`$ and $`(Y-X)/\alpha`$ lie in $`[\cos A,1]`$, $`\sec A-1\le.503A^2`$, and the lower bound on $`\kappa`$ above applies. Let $`r/2\le h\le B/4,\ |y_0|\le h,\ s_0=s e^{-2\alpha y_0}`$. Then $`s_0/s\in[2^{-1/4},2^{1/4}]`$ and $`(1-s_0)/(1-s)\in[3/4,5/4]`$ by concavity of $`1-e^{-x}`$. In particular

```math
|\zeta''(x+i y_0)|=\frac{4\pi cr\alpha s_0}{|1-s_0 e^{2i\alpha x}|^2}\le5\tau ,
\qquad |\zeta''(x)|\le2.02\tau .
```

Put $`f=\log\Lambda+\Re\zeta(i y_0)`$. Taylor expansion first on the real segment to $`u_0`$, then on the vertical segment, gives

```math
f\le .28\tau+10|D|h+2.5\tau h^2 \le 4c h^2,\qquad
f/(rn)\lt.2 .
```

Here $`1.01u_0^2\le.28`$, $`\tau\le.45c`$, $`|D|/c\le.1`$, $`h\ge1/2`$, and for the last inequality use $`|D|h/(rn)\le |D|/(8\pi jr)\le1/(80\pi)`$ and $`\tau h^2/(rn)\le1/(16S)`$.

Where $`|z(x+i y_0)|\ge1,\ |x|\le L`$, the exact modulus formula yields

```math
.2\tau x^2\le \frac{rn}{2}\frac{4s_0\sin^2(\alpha x)}{(1-s_0)^2}
\le\frac{rn}{2}\big(e^{2f/(rn)}-1\big)\le1.5 f .
```

The first inequality uses $`\sin(\alpha |x|)\ge2\alpha |x|/\pi`$ and the bounds on $`s_0`$ and $`|\zeta''(0)|`$. Thus $`\tau x^2\le30 c h^2`$ there.

On a horizontal line at height $`\pm h`$ containing no root, the region $`|z|\ge1`$ is empty or a centered interval $`[-X_h,X_h]`$. The absolute net change of argument of $`1+z`$ is bounded by

```math
3\pi+2 X_h\big(10|D|+5\tau(X_h+h)\big)\le3\pi+410 c h^2
```

with $`X_h=0`$ for the empty region. Indeed on each exterior interval take the principal argument. On the middle interval use a continuous argument of $`z`$ plus the principal argument of $`1+1/z`$. These three principal arguments each have range of width at most $`\pi`$. The remaining change is bounded by integrating $`|\zeta'|`$, using the second derivative bound above. For the numerical inequality use

```math
10|D| X_h\le\tau X_h^2+25D^2/\tau\le35 c h^2,\qquad
5\tau X_h(X_h+h)\le170 c h^2 ,
```

where $`D^2/\tau\le\sqrt{d/40}\le d/20`$. The argument principle on the annulus $`e^{-2\alpha h}\le|v|\le e^{2\alpha h}`$ now gives $`N(h)\le200 c h^2`$ for the number of roots with $`|\Im u_*|\le h`$, counted with multiplicity. Indeed $`1+z=P(v)/(v^{np}(1-sv)^{nr})`$ has no poles there, and the sum of the two argument bounds divided by $`2\pi`$ suffices. Use a right limit for a root on the boundary when $`h\lt B/4`$.

Finally take $`a'=2\pi d,\ H_0=r/2`$. Integrating the counting bound up to $`B/4`$ and the degree bound thereafter gives

```math
\begin{aligned}
\sum_{|\Im u_*|\ge H_0}m_*e^{-a'|\Im u_*|}
&\le a'\int_{H_0}^{\infty} e^{-a'h}N(h)\,dh
\\ &\le 200 c e^{-\pi c}\left(\frac{r^2}{4}+\frac{r}{2\pi d}+
       \frac{2}{(2\pi d)^2}\right)+dB^3 e^{-\pi d B/2}.
\end{aligned}
```

The first term is at most $`.54 c^3 e^{-\pi c}\lt1.3\cdot10^{-11}`$ since $`r\le c/10,\ c\ge10`$. The second is at most $`(d B)^3e^{-\pi d B/2}\lt10^{-40}`$ since $`dB\gt69`$. Divide the sum by $`1-e^{-\pi c}`$ to bound the absolute logarithms. The last correction is at most $`n s^n/(1-s^n)\lt10^{-40}`$ by $`s^n=e^{-2\pi cB}`$ and $`n\le2dB^2`$. This proves the stated remainder, below the $`100 e^{-9\pi}/(1-e^{-9\pi})`$ budget alone.
