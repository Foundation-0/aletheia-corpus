# Golden return grids | 27 December 2026

[Package](deliverable/README.md) · [Proofs and tables](deliverable/FINDINGS.md) · [Verification report](deliverable/REPORT.md) · [Recursive why-peel](WHY_PEEL.md)

**Result.** Two consecutive readings of $23x+31y$ modulo one on the golden return set identify exactly $5^{[4\mid n]}229^{[114\mid n]}$ points per observed pair. The first failure is at time four. At time 24 the Smith factors are $(144,720)$, with 103,680 fixed points and 20,736 distinct pairs.

## Exact formulas

For $M=((m,-\varepsilon),(1,0))$ with rows as shown, take $U_0=0,U_1=1,U_{j+2}=mU_{j+1}-\varepsilon U_j$. Put $C_0=1,C_{j+1}=-\varepsilon U_j,V_j=2C_j+mU_j$. Use absolute time for negative powers.

$$
d_1=\gcd(C_n-1,U_n),\quad\Delta=1+\varepsilon^n-V_n,\quad d_2=|\Delta|/d_1.
$$

Use $(0,0)$ if $d_1=0$. Each zero factor gives a free circle. Otherwise the fixed point count is $|\Delta|$ and the axis spacing is $1/d_1$. Set $s=\gcd(m,2)$ and $b=2$ when $m$ is odd and $3\mid n$, with $b=1$ otherwise.

| Time and sign | $d_1$ | $d_2$ |
|:---|:---|:---|
| $2r,\ \varepsilon^r=-1$ | $\lvert V_r\rvert$ | $\lvert V_r\rvert$ |
| $2r,\ \varepsilon^r=1$ | $s\lvert U_r\rvert$ | $\lvert m^2-4\varepsilon\rvert\lvert U_r\rvert/s$ |
| $2r+1,\ \varepsilon=1$ | $w=\lvert U_{r+1}+U_r\rvert$ | $\lvert m-2\rvert w$ |
| $2r+1,\ \varepsilon=-1$ | $b$ | $\lvert V_n\rvert/b$ |

For any primitive row $(a,b)$ choose $au+bv=1$. Then $R=b^2+mab+\varepsilon a^2$, $t=v(mb+\varepsilon a)-ub$ and $h=\gcd(R,t^n-1)=\gcd(R,C_n-1+tU_n)$. The hidden points are $(b,-a)x$ with $hx=0$. When $d_1>0$, $\gcd(R,d_1)\mid h\mid\gcd(R,d_2)$.

For the golden row above, $R=1145,t=148$. Nontrivial losses $5,229,1145$ have shortest squared distances $5/5^2,205/229^2,1025/1145^2$. The cyclic Fibonacci carry theorem excludes odd lengths and gives sharp minimum Hamming distance $n/2$ at even lengths.

For $\varepsilon=1$, traces $-1,0,1$ have orders $3,4,6$. The boundary $|m|=2$ gives a shear up to sign. Larger absolute traces are hyperbolic. For $\varepsilon=-1$ only trace zero escapes hyperbolicity. Every modulus $q>0$ returns within $q^2$ steps, exactly at times with $q\mid d_1$.

## Evidence and limits

- Both independent programs passed `-I -B`, `-I -O -B` and `-I -B -W error`. All six outputs agree on 3,844 rows. SHA-256 is `8da16d9c5bbd994e262ed70d5bab9e17650192b24ae53476fc0a4462ab490a91`.

- Lean 4.37.1, `import Init` only. `lake build --wfail` and `leanchecker --fresh -v Golden` both returned 0. All 93 axiom lists passed. No proof holes or custom axioms. The final build and replay peaked at 357,784 and 402,420 KiB RSS. Earlier runs exceeded 500 MiB RSS before the local library copy.

- The three public documents passed strict duplicate and prose checks with zero warnings or failures. All nine manifest entries verified. No build or bytecode caches remain in the package.

- The why-peel passed all eight checks. The denominator 32 grid erases the odd-order obstruction. The time-four counterexample restores it. The conic bound and its witnesses determine the metric cost.

- **N0** covers the prior negative norm grid and standard algebra. **N1** covers the joint observation law, exact cycle and sharp distances relative to the local material checked. **N2** remains unverified. No external priority search was made.


The circle proof assumes an explicit covering structure. Its real interpretation, mixing, greedy digit argument and real approximation limits are in prose. Golden optimality for the lower limit is restricted to positive integer metallic traces. The comparison with $\pi$ uses the all-denominator infimum.
