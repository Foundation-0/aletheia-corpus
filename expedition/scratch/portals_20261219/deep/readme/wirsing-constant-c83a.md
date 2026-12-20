# C_83a: The Wirsing Constant (355-Digit Zero-Float Certified Enclosure)

## Result Summary

- **Constant**: $C_{83} = |\lambda_2|$, the subdominant eigenvalue modulus of the Gauss-Kuzmin-Wirsing transfer operator.
- **Previous live record (`[GuptaC832026]`)**: 344 certified digits (349-decimal endpoints, width $81898 \cdot 10^{-349} \approx 8.19 \times 10^{-345}$).
- **New certified enclosure**: 355 shared certified decimal digits (360-decimal outward-rounded endpoints, width $47725 \cdot 10^{-360} < 4.78 \times 10^{-356}$).
- **Strict improvement**: strictly nested inside `[GuptaC832026]` on both sides, reducing the interval width by a factor of **> 171,605,245,389x** ($> 1.71 \times 10^{11}\times$, over 11 orders of magnitude).

### Certified Endpoints (360 decimal digits each)

Shared first 355 digits:

```text
0.30366300289873265859744812190155623311087735225365
  78951882454814672269952942469109843408119343636368
  11098272263710616938474614859745801316065265381818
  23787913244613989647642974095044629375949048702977
  28772511058335175922044472408659119650778105589295
  79186714752925653642591844121784234492057255294269
  10040657788006767324303643964013896927671340737822
  86711
```

Followed by:
- **Lower bound**: `29629` (full 360-decimal floor)
- **Upper bound**: `77354` (full 360-decimal ceil)
- **Width**: `47725 * 10^-360`

## Proof Method

1. **Wirsing positive operator and Collatz-Wielandt bracketing**:
   Define Wirsing's positive linear operator $V$ on $C([0,1])$ by
   $$(Vh)(x) = \sum_{k=1}^\infty \left[ \frac{1+x}{(x+k)^3 (x+k+1)} h\!\left(\frac{1}{x+k}\right) + \frac{k}{(x+k+1)^2} \int_{\frac{1}{x+k+1}}^{\frac{1}{x+k}} h(t)\,dt \right].$$
   If $h \in C([0,1])$ satisfies $h(x) \ge h_{\min} > 0$ and $\sup_{x \in [0,1]} |(Vh)(x) - \mu_0 h(x)| \le \varepsilon$ with $0 < c_- := \mu_0 - \varepsilon / h_{\min} \le c_+ := \mu_0 + \varepsilon / h_{\min} < 1$, then $c_- h \le Vh \le c_+ h$ on $[0,1]$, and unconditionally $c_- \le C_{83} \le c_+$.

2. **Exact dyadic polynomial witness (`witness_c83a.json`)**:
   $h(1/2 + y) = 2^{-B} \sum_{n=0}^{D-1} a_n (2y)^n$ with $D = 750$, $B = 1480$, and $\mu_0 = \text{mu0} \cdot 2^{-B}$.

3. **Zero-float positivity certification**:
   Exact integer interval Horner evaluation on 32 dyadic subintervals of $u = 2y \in [-1, 1]$ certifies $\min_{x \in [0,1]} h(x) \ge 0.605443 > 0$.

4. **Exact Hurwitz-zeta Taylor expansion of $Vh$**:
   Using the exact partial-fraction identity for $M(x^m)$ and differentiating, $(Vh)(1/2 + y)$ is expressed as an exact linear combination of Hurwitz zeta functions $\zeta(j, 3/2 + y)$ and $(3/2 + y)\zeta(j+1, 3/2 + y)$. Its Taylor coefficients $d_r$ in $(2y)^r$ for $0 \le r < R = 1210$ are computed in certified integer ball arithmetic at working precision $B_{\text{work}} = 1740$ bits, using relative-scaled Hurwitz zeta balls $2^{B_{\text{work}}}(3/2)^s \zeta(s, 3/2)$ certified via completely monotonic Euler-Maclaurin remainder bounds (for $s < 600$) and integral tail bounds (for $s \ge 600$).

5. **Elementary Cauchy tail bound**:
   For $|z - 1/2| = 1$, every $w = 1/(z+k)$ ($k \ge 1$) lies in $D(1/2, 3/2)$ (since $1/(z+1)$ maps $|z-1/2|=1$ to the circle with diameter $[2/5, 2]$), so $|h(w)| \le H_{\max} := \sum_{n=0}^{D-1} |a_n| 3^n \cdot 2^{-B}$ and $|(Vh)(z)| \le 17 H_{\max}$. By Cauchy's inequality, $|d_r| \le 17 H_{\max} 2^{-r}$, giving $\sup_{|y| \le 1/2} |\sum_{r=R}^\infty d_r (2y)^r| \le 17 H_{\max} 2^{-R}$.

## Verification

```bash
python3 -W error verify_c83a.py
```

- Pure Python 3 standard library (`json`, `math`, `os`, `sys`, `time`, `fractions`).
- Zero floating-point literals, zero `float` calls, zero `/` true divisions (AST-verified).
- Exits `0` with `0` warnings under `python3 -W error` in ~14 seconds.
- Rejects `7/7` planted negative controls (non-positive $h$, shifted $\mu_0$, corrupted $a_5$, truncated $R$, corrupted Hurwitz zeta entry, negated $\mu_0$, and over-optimistic claimed bound).
