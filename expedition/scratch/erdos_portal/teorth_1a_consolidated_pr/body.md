This branch combines the two open pull requests for the [1a](https://teorth.github.io/optimizationproblems/constants/1a.html) upper bound into one branch cut from current `main` (`49382f8`), following the consolidation guidance in `CONTRIBUTING.md`.

The rows are in date order, and each keeps its contributor's reference key, wording, asterisk and credit unchanged:

1. **#1072** by @dwgx (Xue Kang): $1.502664611739461674$\* [Kang2026-1a], a 524,288-cell step function. The commit is cherry-picked with Xue Kang's authorship, and the row, reference, contribution note and progress entry are as submitted.
2. **#1133**: $1.502664611731$\* [Arifuddin2026-1a]. This refines Xue Kang's 524,288 heights from #1072, so it depends on that pull request. Its row, reference, note and progress entry are also as submitted.

The README cell was re-read from current `main` and changes only the 1a upper bound, to the lower of the two values, $1.502664611731$\*. No other README row changes. The diff against `main` touches only `README.md`, `constants/1a.md` and `progress.md`.

No other open pull request touches `constants/1a.md`. The two reference keys are distinct. `python3 -B scripts/check_pages.py` gives the same output as on `main` (0 errors, 1 warning, 3 notes, all already present).

If this is merged, #1072 and #1133 can be closed as superseded. If either contributor would rather keep a separate pull request, this branch can be dropped.

AI assisted with the construction, verification and submission of [Arifuddin2026-1a] and with preparing this consolidation. The AI-use disclosure of [Kang2026-1a] is kept as written in #1072.
