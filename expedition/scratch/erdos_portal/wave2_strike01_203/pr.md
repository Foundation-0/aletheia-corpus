Give every prime through a million its best possible choice of coset. How many more primes would it take to cover the exponent plane?

At least **2,137**, each greater than a million and each with $|\langle2,3\rangle\bmod p|>20000$. The calculation allows 78,599 primes before it starts counting the additional ones. There is no period cutoff in this bound.

The distinction I needed in the distortion argument was between two conditions that see transverse lines modulo $q$ and two that may avoid each other. Removing the diagonal terms gives two sharp coefficients. At $q=5$ they are $35/36$ and $25/18$. The proof of sharpness is local. The number of additional primes is a lower bound.

At period 5040 the explicit multiplier covers 18,217,229 of the 25,401,600 pairs and survives every one-prime replacement. At period 1441440 the upper bound on the covered fraction is $365797/421200$. Even allowing translated classes for the usual power factorisations leaves a gap.

[Erdős 203](https://www.erdosproblems.com/203) remains open. The [forum](https://www.erdosproblems.com/forum/discuss/203) and the [October quotient calculation](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools) already give the small-period context. The argument here applies the [distortion method](https://arxiv.org/abs/2211.01417) to the two exponent coordinates.

The two computations agree on every prime and character and on the sums for all 82 charged layers. All 29 mutations were rejected. Three isolated runs produced the same certificate.

```sh
cd erdos_203
sha256sum -c SHA256SUMS
python3 -I -B check.py
python3 -I -O -B check.py
python3 -I -B -W error check.py
```
