The two terms in $3k_n\Sigma_n=\epsilon-\delta(-1/2)^n$ can have the same 2-adic order at only one shell for nonzero rational fluxes. The ratio of their odd parts decides whether the correlator gains one bit, many bits or vanishes.

The study in `studies/sabra-2adic-valuation/` classifies every such ratio and derives a signed carry formula for finite sums of every positive integer power of the correlator. Even and odd powers split at the resonant endpoint. Changing the shell spacing to three also gives a useful control. The full slope transfers to the prime three when the invariant changes with the spacing. With equal fluxes the first shell cannot distinguish these choices and the second can.

**N1** for the exact replay of [L’vov et al. (1998), equation 16](https://doi.org/10.1103/PhysRevE.58.1811) in the repository's sign convention and [Legendre's formula](https://arxiv.org/abs/1907.11902). **N0** for priority of the valuation results in this application. The calculation concerns rational correlations and makes no claim about measured intermittency.

All 50,473 checks reproduced `CERT.json` byte for byte in three isolated modes. To replay from the study directory, run `python3 -I -B verify.py | cmp - CERT.json` and `sha256sum -c SHA256SUMS`.
