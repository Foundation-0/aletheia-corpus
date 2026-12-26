## A lower bound for signed autoconvolution

I obtain

$$
C_{1d}\ge\frac{10^{12}}{749999999769}=1.3333333337440000001264\ldots
$$

The [19 December catalogue](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/1d.md) gives $100000000009/75000000000$ for the strongest starred lower bound. The increase is $5450000000693/18749999994225000000000$. This more than triples the margin above $4/3$.

The initial Fourier crossing already restricts where the measure can put its mass. I use that information twice. It picks a short interval, or two reflected intervals, in which we can change the measure at low cost to the earlier Fourier tests. Within each cell the cumulative mass contracts distances up to the density cap of two, so a squared monic quadratic integrates to at least $w^5/2880$ against a cell of mass $w$. Centring the exponential determinants then leaves room to remove $231/10^{12}$ while keeping the initial and current values exact.

The argument extends [Kirschenman's transfer](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md) and [Tiruviluamala's window estimate](https://github.com/theslyprofessor/opt-certs-2026-12/tree/60e0f649326471dcabdcb41126161139123e6f12/C_1d_v1). It uses [Tomar's published verification](https://hexagonmath.org/pdf/2611.00395v1#page=13) of the nested certificate. I authenticated part 000 and its header. I did not replay all 2,048 parts.

## Verification

Run `./replay.sh` in `studies/extremal-optimization-records-wave3`.

- The 16 Lean 4.36.0 theorems check the rational certificate and algebraic reductions, including finite descent. Both kernel replays pass. All reported axioms lie in the standard three.
- An independent integer and rational verifier checks 1,051 primary comparisons, the geometry of 23 distinct ellipses, and all 208 window and frequency combinations. The upper bound on the tube error is $997382470/10^{15}<10^{-6}$. All 16 mutations fail as intended.
- Three isolated runs agree byte for byte. Output SHA-256 is `aad40c94ab155152803fdebe86a9902103672e19bac21065813f3db89eaddf71`.

The continuous proof is in `proof.md`. This is an unrefereed candidate improvement to the pinned catalogue. AI assistance was used for research, implementation and writing.
