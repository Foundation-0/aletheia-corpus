# Rational spherical codes in dimensions 21 through 24

See the [Door 33 report](DOOR33_SPHERICAL_CODES_DIM22_23_REPORT.md) for results, attribution and the scope of the comparisons. The [CSV index](comparisons.csv) links each record to its source size. All comparisons are local to the December 29, 2026 snapshots. No submission has been made.

## Offline verification

Run from the study directory with Python 3.10 or later. No external libraries or network access are needed for the certificates.

```bash
export CUDA_VISIBLE_DEVICES=""
python -I -B verify_door33_spherical_codes.py
python -I -B prior_art/check_pins.py
python -I -B prior_art/literature/screen.py
bash run_r4.sh
```

The final command reruns the geometric and literature checks in three interpreter modes and refreshes the receipts. The [recorded receipt](receipts/R4.txt) uses Python 3.14.8. The verifier reads the JSON files, both original Cohn formats, the selected coordinate sources, two polynomial root pages, the comparison CSV and the review archive. The separate pin check covers the later snapshot and the seed inventory.

## Data format

Each [JSON file](codes/) contains a matrix of integer rows, a column weight vector and squared row norms. The unit vector for row $r$ has components $r_j\sqrt{w_j}/\sqrt{\text{norm2}}$. In every improvement $w_j=1$ and the positive denominator is an integer square root. Read the JSON integer tokens at arbitrary precision. JavaScript's default number parser loses precision here.

* `t2` holds the reduced numerator and denominator of the positive maximum cosine squared. `pair` is the first maximizing pair in lexicographic order, indexed from one. `multiplicity` counts all such pairs.
* `interval` gives certified lower and upper decimal endpoints. `ceiling` rounds the maximum upward to twelve places. `cohn_n` gives the source size after accounting for deletions.
* `ticks` is the change in units of $10^{-12}$, positive for an improvement. `below_decimal` includes ties with the same ceiling. The comparison CSV's `export` column selects the 77 nonredundant improvements.
* [SHA256SUMS](codes/SHA256SUMS) is relative to `codes/`. [The review ZIP](review_integer_directions.zip) contains the same unweighted integer directions as the selected JSON files, one comma-separated row per point. Normalize each row separately. The archive contains no author identity or contact information.

## Rebuild from saved directions

```bash
export CUDA_VISIBLE_DEVICES=""
python -B build_codes.py
python -B export_review.py
python -I -B verify_door33_spherical_codes.py
```

The builder imports [analytic controls](families.py) and consumes the saved search directions. It uses the standard library and exact arithmetic. A changed coordinate file fails the pinned manifest check. Keep raw source files byte-for-byte intact. The optional numerical searches are described in [design_search](design_search/README.md) and [search](search/README.md). Replaying them is unnecessary to establish any bound.
