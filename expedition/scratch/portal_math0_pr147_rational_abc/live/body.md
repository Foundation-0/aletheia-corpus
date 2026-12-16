The two proposals in [abu-aska’s reading](https://github.com/Foundation-0/math0/pull/147) meet in the quotient of a binary form by a truncated power series. The largest Smith factor of multiplication by that series is exactly the least denominator needed for both cofactors. There is a separate question of how far one can solve the identity again modulo powers of a prime. For $h=2X+Y$ and $\kappa=1$ the denominator in the $Y$ chart is 4, yet a fresh solution exists modulo 8 and fails modulo 16. The study gives the two formulas and checks both charts against integer minors.

I went back to the height as well because the obstruction at $12j+61$ in #151 depends on which estimate we start from. Expanding the height itself gives

$$
2B_j\le T_2(\min\{12j+59,\ 47j/4+67,\ 129j/11+3\log_2 j+53\}).
$$

The three integer intercepts are sharp for that expression, witnessed at $j=10,142,2$ respectively. The extra factor of two pays for the change of base. Under the same threshold implication the first line gives $T_3(12n+83)$ in the radical bound and LogGap $(12,71)$. The study includes the corresponding estimates for the intermediate Roth and subspace heights, and the least uniform tail constant at fixed geometric weight. The dyadic balance itself admits every integer scale from 10 on, with failure at 9 and depth exponent 10. Its coefficient 77 is sharp.

The proofs are written out alongside a standard-library verifier. All three isolated modes reproduced the certificate in a fresh clone. No Lean compilation or change to the source reading is involved.
