This branch combines the three open pull requests for the [49a](https://teorth.github.io/optimizationproblems/constants/49a.html) lower bound into one branch cut from current `main` (`49382f8`), following the consolidation guidance in `CONTRIBUTING.md`.

The rows are in date order:

1. **#1093** by @theslyprofessor (Nakul Tiruviluamala): $>1.571635184070193$\* [Tir2026-49a]. The commit is cherry-picked with its original authorship.
2. **#1127** by @mnn31 (Manan Gupta): $>1.571642688886$\* [GuptaC492026b]. Both commits, including the Lean-proof follow-up, are cherry-picked with their original authorship.
3. **#1135**: $>1.571689079515775735$\* [ArifuddinC492026], which builds on [GuptaC492026b].

Each contributor's row, reference key, links, date, asterisk, contribution note and progress entry are kept exactly as submitted. #1135 had carried copies of the two earlier rows and paraphrased the [GuptaC492026b] contribution note and progress entry. Those copies are dropped here, and Manan Gupta's own wording from #1127 is used. The only change outside the new row is a restored blank line before the [GuptaC492026b] contribution note, which the merge of two adjacent insertions had removed.

The README cell was re-read from current `main` and changes only the 49a lower bound, to the best value in the cluster, $>1.571689079515775735$\*. No other README row changes. The diff against `main` touches only `README.md`, `constants/49a.md` and `progress.md`. The three reference keys are distinct, and no other open pull request touches `constants/49a.md`.

`python3 -B scripts/check_pages.py` produced the same output as on `main` (0 errors, 1 warning, 3 notes, all already present).

If this is merged, #1093, #1127 and #1135 can be closed as superseded. If either earlier contributor would rather keep a separate pull request, this branch can be dropped.

AI assisted with the search, verification code and exposition of [ArifuddinC492026] and with preparing this consolidation. The AI-use disclosures of [Tir2026-49a] and [GuptaC492026b] are kept as written in #1093 and #1127.
