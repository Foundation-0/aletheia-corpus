At step 2152 the constant digit is 1409 and the first height contributes another 2558. Their sum is 3967. This gives order three at height one and order two thereafter, a direction of cancellation we missed in the smaller range of #145.

The proof in `studies/fermat-quotient-order34-lifts/THEOREMS.md` extends the calculation to arbitrary steps. If two indices survive the first test their quotients give the same reduced fraction, so the support is a prefix of its denominator’s multiples. The next two tests reduce to a quadratic congruence and an affine equation. At 13 this gives order at least four at height one for the entire class $s\equiv424\bmod13^4$.

The certificate covers all steps at every height for the odd primes through 1000, and all $3\le s\le p$ through 5000. Among those 1,546,798 pairs only $(7,4),(17,10),(29,8),(3967,2152)$ reach order three. The only fourth-order prefix is $(17,10)$ from height three. The counts make no prediction about the distribution of primes.

All three isolated Python modes reproduced the certificate. Independent factorial products check the four prefix examples and all 47 third-order pairs in $p\le s<p^2$ through 1000. The verifier rejects 15 altered predictions. The workflow is scoped to the study and its own file.

Related to #54.
