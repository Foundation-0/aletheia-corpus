# Two-adic cancellation in the Sabra shell law

The [two constant fluxes](../../turbulence/model.js#L15-L21) fix a
rational sequence $3k_n\Sigma_n=\epsilon-\delta(-1/2)^n$.
With $k_n=k_0\,2^n$ the two numerator terms can have the same 2-adic
order at just one shell. At that shell their difference can gain
arbitrarily many bits or vanish exactly.

For nonzero rational amplitudes put $A=v_2(\epsilon)$, $B=v_2(\delta)$.
Away from $n_*=B-A$,

$$
v_2(\Sigma_n)=\min(A+n,B)-2n-v_2(k_0).
$$

At a nonnegative tie add
$v_2(2^{n_*}\epsilon/\delta-(-1)^{n_*})$. Equal fluxes give zero at
shell zero and slope $-2$ from shell one onwards.

[The analysis](ANALYSIS.md) proves the formula, classifies the ratios
at every jump depth and computes the order of every finite sum
$\sum_{n=0}^N\Sigma_n^m$. At a tie the odd and even powers behave
differently. The signed carry calculation also handles exact zeros.
[Further tests](FUTURE_BACK_UNLOCKS.md) use adjacent shells to separate
changes in spacing from changes in the invariant.

## Reproduce the arithmetic

From this directory, with Python 3.10 or later and the standard library,

```sh
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
sha256sum -c SHA256SUMS
```

The certificate records 50,473 checks, including 1,008 direct power
sums compared with the integer expansion and its carry calculation.
`null` in an order or jump denotes $+\infty$. The proofs cover
arbitrary orders. The finite tests exercise their implementations.

## Prior work and scope

**N1** for the exact replay of the shell balance in
[L’vov, Podivilov, Pomyalov, Procaccia and Vandembroucq (1998)](https://doi.org/10.1103/PhysRevE.58.1811),
equation 16 with $\Sigma_n=-S_3(k_n)$, and the classical
[Legendre factorial identity](https://arxiv.org/abs/1907.11902).
**N0** for priority of the cancellation and finite-sum results in this
application. The calculation assumes exact rational amplitudes.
It makes no inference about anomalous scaling from finite-precision
trajectories.
