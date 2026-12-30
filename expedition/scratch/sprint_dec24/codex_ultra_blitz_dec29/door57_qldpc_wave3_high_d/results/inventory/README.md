# What the comparison measures

`snapshot.json` records the main commit, each open pull request head and its own file changes since the merge base. It also records GitHub's status for every pull request numbered 19060 through 19101. The check reads two live listings around the fetch and checks again after the full scan. The timestamp applies to this snapshot only.

`board.csv` has one row per main submission plus one row for each added or modified submission in each open pull request. Deletions leave the main entry in the comparison. A correction can therefore contribute both a main and a proposed version. The Git blob IDs identify the JSON and certificate used in each row. The scanner reads the documents, including those whose filename differs from the parameters. The reported distance is the competitor's claim. The `proved` column uses the lower bound the pinned upstream verifier accepts from its certificate, defaulting to one. This scan does not independently re-certify competitors.

`thresholds.csv` gives a search grid for lengths 1–200, row weights 4–8 and distances 6–16. Locality 0 means single layer, 1 means bilayer and 2 means unrestricted. At each point, `k` is the largest CSS dimension with length and weight at most the limits, distance at least the target and locality at least as strict. `css_k_all` drops locality and `all_k` also includes general stabilizer codes. `packed_k` is the greater of the CSS cell value and the best certified placement of smaller CSS codes in that cell, allowing repetitions. The final comparison uses the full inventory directly.

## Reading the Pareto table

- The official CSS cell is the candidate's tightest locality and weight class. Raw maximum row weight also enters every comparison. `cell_k_gain` is the candidate's dimension minus the best qualifying dimension on main or any open PR. Zero as a baseline means the set of competitors is empty. `dominated_in_cell` counts entries the candidate strictly improves on at least one axis while matching or improving the other three.
- `css_unrestricted_gain` drops locality. `all_types_gain` also pools CSS with general stabilizer codes, which upstream ranks separately. These diagnostics distinguish records that require a particular track.
- The placement columns use upstream's exact knapsack routine. The first uses main only, the second also uses the open submissions and the third treats other independently certified candidates as available. The claimed placement is a sensitivity check that trusts every competitor's reported distance.
- A `HOLD` occurs on a slug conflict, a four-parameter tie across either code type, a shared official fingerprint including the tested local Hadamard images, a CSS cell blocker, a conflicting candidate or a matching certified placement. All open submissions count, regardless of CI status. No circuit exception is applied. The optional `--all-css` flag requires a positive locality-independent CSS gain.
- Fingerprints and Weisfeiler–Leman signatures use the pinned verifier for every competing code with matching length and dimension. Length and dimension are invariant under a change of generators or a qubit permutation. A shared signature is a warning. A verified lower-weight logical on a peer rules out equivalence to a candidate with an independently certified larger minimum because qubit relabelings and local Clifford gates preserve weight. `wl_unresolved` flags cases still needing review. The comparison does not establish novelty outside the repository or classify all codes under local Clifford operations.
- `d_only_peers` lists competitors in the cell whose only strict loss is distance. Review these even when the candidate improves other axes against different entries.

## Reproduction

Run from the project root with Python 3.11 or newer in the challenge environment. Git and an authenticated GitHub CLI are needed for the refresh. The comparison reads the private bare clone in `.work/board/base.git` and leaves the challenge checkout unchanged.

```bash
source env.sh
"$PYOFF" inventory.py current
"$PYOFF" inventory.py refresh
"$PYOFF" inventory.py compare
```

`current` only checks the live commit and open PR heads. It returns one on change. `refresh` replaces the snapshot, inventory and search grid. `compare` reads the pinned snapshot and candidate JSONs, then writes `results/pareto_table.csv` and returns one on a hold. Run `compare` alone to repeat a comparison against an existing snapshot in this workspace. The comparison assumes the candidate distances have passed the separate exact checks.

For a rapid recheck of open PRs after verifying the file manifest, `refresh --reuse-main` can reuse an existing full main scan. It requires the identical main commit and matching Git object IDs for every code and certificate. A different commit triggers a full scan. All open PR code changes are read anew in either mode. The snapshot records `main_full_read_utc` when reusing main.
