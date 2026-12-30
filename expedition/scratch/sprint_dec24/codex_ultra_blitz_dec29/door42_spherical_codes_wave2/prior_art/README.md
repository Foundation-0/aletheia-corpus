# Snapshots and attribution

Use Henry Cohn, [Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543), for the data citation. The [live table](https://spherical-codes.org/), [plain export](https://spherical-codes.org/plain) and [submission rule](https://spherical-codes.org/upload-code) supplied the comparison inputs. These files capture public data. All credit for the original coordinates and table entries remains with their listed contributors.

* [sources.csv](sources.csv) records URLs, local save and HTTP response times in UTC, byte lengths and SHA-256 of the response bodies. Each body has a sibling `.headers` file. The initial, second and final pairs have stems `cohn`, `latest` and `closing`. They are complete site-wide downloads. Only dimensions 13–20 and 25–32 enter the expansion and study. The [change list](../receipts/snapshot_changes.txt) compares both rechecks with the first pin.
* [benchmarks.csv](benchmarks.csv) expands the first table over all 15,664 in-scope sizes. It carries the actual source size, original decimal, any minimal polynomial and the unformatted reference. All three expansions are independently reconstructed in the verifier. The verifier requires agreement of the benchmark and credit for every certificate.
* [coordinate_credits.csv](coordinate_credits.csv) combines the 1,191 downloads in [seeds/sources.tsv](seeds/sources.tsv) with the explicit table credits and first-pass logs. The TSV fields in order are local completion time, HTTP date, SHA-256, name and URL. Use `python3 -I -B prior_art/index_seeds.py | cmp - prior_art/coordinate_credits.csv` from the study root. [fetch.py](fetch.py) was run with arguments `220 100`. It skipped rows with polynomials and prioritized Joseph Ryan Crawford through size 220, then included other contributors through size 100. The additional geometric reference files for 18/96, 19/102, 25/55, 25/72 and 27/59 have separate entries in [sources.csv](sources.csv).
* [Sloane's catalogue](https://neilsloane.com/packings/) with R. H. Hardin, W. D. Smith and others was [checked](sloane.html#DIM13). The in-scope lists contain the 13-dimensional 16- and 32-point entries, plus the Nordstrom–Robinson and Barnes–Wall examples in dimension 16. No Sloane coordinate download was required for the wins. [Crawford's project](https://github.com/jrc-exp/spherical-codes-records) describes previous algebraic searches, point deletions and local refinement. The saved README gives context for attribution.

A [fourth download](release/) followed R4. Its two .pin files give URLs, UTC times and body digests. The [separate check](release/check.py) compares the minima over all larger sizes with the certified ledger. See the [18:18 UTC receipt](../receipts/freshness.txt).

## Historical comparison

The four data records in [archives/sources.csv](archives/sources.csv) were retained from the Wave 1 downloads with their original URLs and UTC times on December 29. The [adapted historical screen](archives/screen.py) checks those hashes, including the decompressed JSON, and restricts the comparison to the new dimension ranges. It uses decimal tokens as fractions and takes the smallest available value among all equal or larger sizes in each dimension. For a given archive, [each line of output](../receipts/archives-isolated.txt) gives its name, dimension, input rows, covered sizes, number at least one unit below the initial Cohn pin, number below by less than one unit, and number equal or above. A unit is 10⁻¹².

* Ilmari Vahteristo, [Three tables of spherical codes](https://doi.org/10.5281/zenodo.23270586), combined table, 15,664 rows. The [data dictionary](archives/vahteristo-README.md) explains the double-precision cosine and the separate status of the public table fields.
* Arhan Canli, [Quantavane spherical codes](https://github.com/arhancanli/quantavane-spherical-codes/blob/main/codes/MANIFEST.tsv), 504 rows using `uploaded_max_cos`.
* Chance Kremer, [certified ledger](https://doi.org/10.5281/zenodo.25018945), 2,720 rows using `certified_upper`.

The archived contributor data are credited under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), subject to the exception for Cohn's fields in the Vahteristo README. The records were preserved unchanged apart from lossless compression of the JSON. This is a metadata screen. It does not recertify the archived coordinate sets or establish worldwide priority.

## Reuse

The pins are immutable inputs to this study. Network collection scripts can change them. Use a separate scratch directory for another collection. Use the main verifier for offline reproduction. The response dates and local save times may differ due to caching.
