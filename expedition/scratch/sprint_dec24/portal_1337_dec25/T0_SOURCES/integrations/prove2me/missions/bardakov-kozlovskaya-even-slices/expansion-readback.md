The function $`f`$ assigns an integer to every triple of nonnegative integers. Fix a natural number $`n`$. For all complex $`\alpha,\beta,z`$, set $`x=\alpha^n`$, $`y=\beta^n`$ and $`\omega=\exp(2\pi i/n)`$. The expansion means

```math
\prod_{k=0}^{n-1}\bigl(z-(\alpha+\omega^k\beta)^n\bigr)
=\sum_{a+2b+3c=n}f(a,b,c)(x+y+z)^a(xy+yz+zx)^b(xyz)^c.
```

Here $`0\le c\le\lfloor n/3\rfloor`$, $`0\le b\le\lfloor(n-3c)/2\rfloor`$ and $`a=n-3c-2b`$.

For $`3c\le n`$ the real slice is $`\sum_b f(n-3c-2b,b,c)u^b`$ over the same range of $`b`$. The sample is $`t/(1+t)^2`$, where

```math
t=(-1)^c\left(\frac{\sin(j\pi/n)}{\sin((j+c)\pi/n)}\right)^n.
```

The sign is outside the power. Outside the intended domain, truncated natural subtraction gives $`f(0,0,c)`$ for the slice when $`3c>n`$. Lean defines division by zero as zero. Neither case occurs in the goal’s sample range.
