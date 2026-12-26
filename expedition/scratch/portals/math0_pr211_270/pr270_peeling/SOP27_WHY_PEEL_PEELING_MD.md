# SOP-27 Recursive "Why?" Peel — `math0#270` `PEELING.md` (`2d8d9702`)

Canonical full peel & 791-check exact-arithmetic verification:
- [REPORT_PEELING.md](REPORT_PEELING.md)
- [verify_peeling_deeper.py](verify_peeling_deeper.py) (`3x R4` SHA-256 `f67dcb2d...`, 791/791 exact integer/`Fraction` checks PASS, 0 floats, 0 asserts)

## Layer-7 T1-T4 False-Bedrock Sieve Summary
1. **Q1 (`R1` Post-Tiling Drop — Hajós-Slack Conjecture REFUTED):**
   - *False Bedrock (T2):* Attributing the torus drop at $R \ge 2$ to Hajós-slack / coordinate-column geometry.
   - *True Bedrock (Abelian Group-Exponent Split):* The $(R+1)\times(R+1)$ lower-Hessenberg Toeplitz lattice $M_m^{(R)}$ has exact $\det(M_m^{(R)}) = (m^{R+1}+1)^R$, zero Hajós columns, zero drop ($\lambda_1^{(\infty)}(\Lambda_m^{(R)}) = m^R$ for all $R\ge 1, m\ge 2$), and cyclic quotient $C_{(m^{R+1}+1)^R}$ ($\operatorname{adj}_{0,R} = (-1)^R$), giving a new infinite rank-1 cyclic peak family $D_{m^R}(C_{(m^{R+1}+1)^R}) = R + 2$. At $R \ge 2$, the product torus $C_{m^{R+1}+1}^R$ has exponent $m^{R+1}+1$ and rejects $\Lambda_m^{(R)}$ because $(m^{R+1}+1)M_m^{(R)-1} \notin \mathbb{Z}^{(R+1)\times(R+1)}$.
2. **Q3a/Q3b (`R3` Residual — Table 1 `"None found"` FALSIFIED):**
   - *False Bedrock (T1):* Assuming Anashin 1-point period exhausts the `#216/#231/#262` algebraic invariants.
   - *True Bedrock:* 3-point Vandermonde $M_1$ strictly separates equal-period maps ($L(x)=9x+4$, $F(x)=x+4(1+x+x^2)$, $G(x)=x+4(1+2x^2)$) across all 84 triples, and at odd primes $p\mid c$, FLT decouples 1-point period from the $(p+1)\times(p+1)$ Vandermonde determinant $(-pc)\mathrm{VdM}$ where $p\nmid c$ is strictly required.
3. **Q5 (`R5` 3-Lens Cubic Cell Stability):**
   - *False Bedrock (T3):* Cubic Bernstein box sufficiency (explicit stable counterexample $T(s)=1-5s+6s^2-2s^3$ on $[0,2]$).
   - *True Bedrock:* Radical-free exact `Fraction` Sturm sequence on squarefree parts of $2\pm T(s)$ decides $|T(s)|\le 2$ for arbitrary $d$-lens cells without radicals.
