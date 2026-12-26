This branch combines the two open pull requests for the [100a](https://teorth.github.io/optimizationproblems/constants/100a.html) upper bound into one branch cut from current `main` (`49382f8`), following the consolidation guidance in `CONTRIBUTING.md`.

The rows are in date order:

1. **#1041** by @d3lefts (Devin Wright, NIGHTFALL): $0.546510163345$\* [NW2026-100aB]. The commit is cherry-picked with its original authorship.
2. **#1136**: $0.546303906949$\* [Ari2026-100a], which uses the three probes of [Tir2026-100a].

Each contributor's row, reference key, links, date, asterisk, contribution note and progress entry are kept exactly as submitted. #1136 had carried a verbatim copy of the #1041 row. That copy is dropped here, so the row is now added only by Devin Wright's own commit. The resulting `constants/100a.md` is identical to the one in #1136.

The README cell was re-read from current `main` and changes only the 100a upper bound, to the best value in the cluster, $0.546303906949$\*. No other README row changes. The diff against `main` touches only `README.md`, `constants/100a.md` and `progress.md`. The two reference keys are distinct, and no other open pull request touches `constants/100a.md`.

`python3 -B scripts/check_pages.py` produced the same output as on `main` (0 errors, 1 warning, 3 notes, all already present).

If this is merged, #1041 and #1136 can be closed as superseded. If Devin Wright would rather keep a separate pull request, this branch can be dropped.

AI assisted with the search, proof and verification code of [Ari2026-100a] and with preparing this consolidation. The AI-use disclosure of [NW2026-100aB] is kept as written in #1041.
