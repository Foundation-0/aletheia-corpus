# Two supplements and nine independent checks

Both review branches start from [080f6dbb8](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). The proposed theorem statements are stronger than the pinned records. The web, repository and issue searches below are bounded, so worldwide priority remains unverified.

## Composite parameters

[The supplement](INERT.md) at `review/triangular-extrema`, commit `b64f4e4c1af1f98745db2f2b75f0f11c1cddc58c`, depends on the [prime proof](PROOF.md) for its Pell, approximation and interval results. The copied proof includes the two proposed corrections. [Filipin, Fujita and Jurasić](https://arxiv.org/abs/2611.25270), [issue 1301](https://github.com/1337isnot1337/solved-conjectures/issues/1301) and the [published argument](https://itsdavis.com/solved-conjectures/results/filipin-fujita-jurasic-triangular-dn-quadruples/proof/) specify prime parameters. Searches for the arXiv identifier, composite parameters, prime powers, products of inert primes and the title found no matching extension. The source proof and repository materials retain the [MIT notice](LICENSE).

The new assertion for any odd parameter excludes the branch where both additional entries contain its full square. Inert products force that branch. For split factors the other branches remain outside the argument. The proof gives a sharp common-divisor constant and separate estimates for adjacent and separated indices. The corrected overview and Taylor coefficients alone are repairs.

## Shifted runners

[The phase budget theorem](MA_PROFILE.md) at `review/shifted-range`, commit `9ae99ad24b9057eacd0e60eaa65018a50943f659`, determines exact minima through one thousandth of a turn on both of Ma’s original boxes. Sources checked include [issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110), Ma’s deposit, the 57-runner extension on main and the weighted extension on research. [MV2’s route 38](https://github.com/munimtechnologies/shifted-lonely-runner/blob/8a6bbef64a49e1fd1a4396ba0a8b43df37ed64bb/RESULTS_rules_br.md) already improved Ma’s numbers by chain optimisation. The all-order lower bounds over continuously varying boxes are the additional claim. A bounded search for the fractions and for phase perturbation optima found no equivalent profile. The unrestricted minima remain open here.

[The nine inputs](shifted.json) are adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Integers encode the shifts with a common denominator. Every row includes the SHA-256 of its source file. Exact radii and all maximizing times were computed by pair crossings, then independently checked by a sweep of scaled integer intervals.

- [Xavier Callens](https://doi.org/10.5281/zenodo.24051700), 63, file `papers/slr_ext_n63/data/certificates/cert_n063.json` inside `slr_ext_n63_2026-10-25.tar.gz`, archive MD5 `1ea8240effee9512d6300eb87766c46c`.
- [Zehao Ma](https://doi.org/10.5281/zenodo.25010443), 64 and 66, [original data](slr_n64_n66_lean4_certs.json), deposited MD5 `c054c8759d506816cc089c078a6ccaed`. No Lean code is used.
- [MV2 of Munim](https://github.com/munimtechnologies/shifted-lonely-runner/tree/8a6bbef64a49e1fd1a4396ba0a8b43df37ed64bb), 65, 67, 79, 80, 82 and 83, files `cover_n0NN.json` with NN the runner count. The two smallest configurations adapt Ma’s family. Credit for the replacement method goes to [Daria Poliakova](https://arxiv.org/abs/2609.23952).

The [additional local minima](near.json) keep these nine speed sets. In each row the fields are the runner count, attained radius, improved rational phases and a cycle of zero-based runner indices with crossing integers. These configurations were derived by solving rational inequalities for successive covering intervals. For each cycle edge the two runners touch at radius r. After changing each of these improved phases by at most 1/20000, some edge has phase change divided by speed at its tail at least that at its head. At the adjusted meeting time the two distances are therefore at least r. The third-runner bounds from the phase theorem hold on this box by direct verification. Since the central phases cover at r, this proves local minimality. These boxes are centred on the improved phases. The separate theorem for 64 and 66 centres its larger boxes on Ma’s original phases. No additional cardinality is claimed.

## Reproduction

Run `python3 -I -B verify.py`, `python3 -I -O -B verify.py` and `python3 -I -B -W error verify.py`. All three outputs matched [the transcript](replay.txt). The two branch checkers run first. A second small-index test then uses common orders within each row, giving 670 pairs in a larger range. The integer sweep independently checks both the original extrema and all nine [right-endpoint witnesses](endpoints.json) for the two phase profiles. To see that the sweep recovers every maximizer, observe that an uncovered point of the open intervals within their full closed cover is precisely a contact of successive interval components. Duplicates at translated times are counted once in the half-open unit interval.

Both branches passed the README and Markdown checks and 13 site unit tests in Python 3.12.16. Hosted checks and publication are pending. No PR was opened.
