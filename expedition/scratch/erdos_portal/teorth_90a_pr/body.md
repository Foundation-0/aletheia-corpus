A distinct covering system has a modulus at most **13081**, lowering the provisional upper bound for [90a](https://teorth.github.io/optimizationproblems/constants/90a.html) by 17.

The starting point is [Sonny’s estimate at 13100](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1). Of the eighteen new moduli, only 13090 is 31-smooth. That class is set aside with the original period kept, as in [Devin Wright’s argument](https://github.com/d3lefts/d3lefts/blob/2652e8d15945e2c2caf46db946866679b7b11fd7/research/optimization/2026-12-16-replays/90a/ONE_PRIME.md). The other seventeen have different largest prime factors. At each such prime, the proper divisors determine when the added class leaves the covered proportion below the loss threshold. In that range a second moment bounds the change in the continuation value. The total cost, including $1/13090$, is below $0.000335173962$.

The main saving comes from averaging the cubic inequality over $1000<q\le10^7$. Under the cubic change of measure the prime coordinates in that block remain independent. With $\phi(t)=27(t-1)_+/(4t^3)$, summing over the number of doublings gives

$$
\sum_{j\ge0}\phi(2^jz)\le\max_{t\ge1}\left(\frac9{t^2}-\frac{54}{7t^3}\right)=\frac{49}{27}.
$$

The resulting multiplier on the infinite tail is below $0.219$. Pairing divisors on the $3745563$ additional 31-smooth integers in $(10^{10},10^{13}]$ saves another $0.000088465440$. With outward rounding, coverage would require

$$
1<0.999885171263-0.781\cdot0.000173715890-0.000088465440+0.000335173962
=0.99999620767491.
$$

[Proof](https://github.com/Foundation-0/math0/blob/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a/PROOF.md) · [Certificate and two exact checks](https://github.com/Foundation-0/math0/tree/294c8ffe1aa0f28273e8b3b142148710b0cdf4ae/teorth_c90a)

Both implementations checked the extension in three isolated Python modes, using the directed MPFR and Arb endpoints of the cited calculation. Each recomputed the cubic moment from the certificate and confirmed that the printed tail endpoint is at least the cubic majorant that the multiplier rescales. Each also enforced every rounded constant stated in the proof. The lower bound is unchanged.

This branch starts at `49382f8`. No open PR touched `constants/90a.md` when the branch was prepared. The page checker produced the same output as on main.

AI assisted with the mathematics, code, checks and drafting. The reported checks were automated on the submitter’s side.
