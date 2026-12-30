# Door 42 · Exact rational spherical codes

The [report](DOOR42_SPHERICAL_CODES_WAVE2_REPORT.md) gives **280 nonredundant improvements** relative to Henry Cohn's December 29, 2026 [table](https://spherical-codes.org/). Every requested dimension has at least three. The [last live comparison](receipts/freshness.txt) was at 18:18 UTC. All bounds are local certificates of feasibility. There has been no upload or independent acceptance.

[Comparisons](comparisons.csv) · [Exact certificates](codes/) · [Seed credits](prior_art/coordinate_credits.csv) · [Review ZIP](review_integer_directions.zip) · [Verification receipt](receipts/R4.txt) · [SHA256SUMS](SHA256SUMS)

## Reproduce offline

Run from this directory with Python 3.12 or later and standard shell tools. The verifier is standalone and uses only the standard library. The last two commands run the three interpreter modes and perform a clean rebuild in temporary storage. They leave the sealed files in place.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum --check --quiet SHA256SUMS
python3 -I -B verify_door42_spherical_codes.py
python3 -I -B audit_release.py
python3 -I -B prior_art/release/check.py
bash run_r4.sh
bash replay.sh
```

The [numerical search](search/README.md) is optional. [A separate replay](search/replay_highlights.sh) tests the three design families and the two largest gains with NumPy, SciPy and a C11 compiler.

## Sources and attribution

Cite Henry Cohn, [Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543). The [pin index](prior_art/sources.csv) and [source notes](prior_art/README.md) cover the three R4 table snapshots, the coordinate inventory, Sloane's catalogue and three historical contributor archives. All starting coordinates for the refinements were served by [spherical-codes.org](https://spherical-codes.org/). Each [comparison](comparisons.csv) identifies the credited source, starting size, URL and SHA-256. The [download ledger](prior_art/coordinate_credits.csv) also credits unsuccessful trials.

* [Joseph Ryan Crawford](https://github.com/jrc-exp/spherical-codes-records) supplied the starting configurations for 264 successful refinements, including the entire 32-dimensional sequence from 179 down to 177 points.
* Henry Cohn's coordinates produced seven refinements at $(17,90)$, $(17,98)$, $(27,74)$, $(29,90)$, $(29,94)$, $(30,89)$ and $(32,82)$.
* Antoine Jay's [66-point file in dimension 26](https://spherical-codes.org/coordinates/26/66) supplied the remaining refinement.
* Eight algebraic starts were generated from formulas or incidence data. The [signed bases](designs/README.md) follow T. Ericson and V. Zinoviev's 18-dimensional 96-point construction and compare with Cohn's 102-point extension. The [Butson lifts](designs/README.md) build on Drew Garman's $(25,72)$ reference. Inspection of the Cohn $(26,72)$ and Jay $(26,74)$ files informed the height pattern. The [affine-plane lift](higher/README.md) draws on Cohn's $(25,55)$ and $(26,57)$ and Crawford's $(27,58)$, and improves an entry credited to Arhan Canli. No public coordinates are loaded by those generators.

## Read a certificate

Each JSON row in `vectors` is `[q, x1, ..., xd]` and means $(x_1,\ldots,x_d)/q$ with $q>0$. Read the integer tokens with arbitrary precision. The field `maximum` gives the reduced numerator and denominator of the cosine itself. `pair` is the lexicographically first maximizing pair with indices starting at one. `multiplicity` counts all maximizing pairs. Each CSV interval encloses the exact maximum to 24 places. `ticks` measures the decrease in upward-rounded 12-place values.

`source_N` is the original table size used for the bound. `prior=inherited` means deletion from that larger size supplied the benchmark. `seed_N` gives the actual starting size for a refinement. `old_pair` refers to the published benchmark coordinates. At $(32,177)$ the benchmark is 177 and the seed size is 179. `covered_by_N` is blank for every result because no larger result in this study makes a smaller one redundant.

The ZIP contains only CSVs of integer numerators, one direction per line. Normalize each row separately. The verifier compares every exported integer with the JSON, which retains the exact denominator. [DATA_SHA256SUMS](DATA_SHA256SUMS) binds the verifier inputs, [codes/SHA256SUMS](codes/SHA256SUMS) binds the individual JSON files, and [SHA256SUMS](SHA256SUMS) covers the study including reports, logs and receipts. Preserve the pinned response bodies byte-for-byte.
