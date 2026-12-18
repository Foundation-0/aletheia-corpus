This branch combines the four open pull requests for the [98a](https://teorth.github.io/optimizationproblems/constants/98a.html) lower bound into one branch cut from current `main` (`49382f8`), following the consolidation guidance in `CONTRIBUTING.md`.

The rows are in date order:

1. **#1074** by @theslyprofessor (Nakul Tiruviluamala): $>1.5681135342728$\* [Tir2026-98a]. The commit is cherry-picked with its original authorship.
2. **#1116** by @ThomasPrellberg (Thomas Prellberg): $>1.5681156341037$\* [Pre2026e]. As submitted, #1116 also carries forward the row $>1.5681135580927$\* [NW2026-98aR2] from the closed #1037 by @d3lefts.
3. **#1119** by @d3lefts (Devin Wright, NIGHTFALL): $>1.56811564231593$\* [NW2026-98aJ], which refines #1116.
4. **#1137**: $>1.56811607689366$\* [Ari2026-98a], which refines [NW2026-98aJ].

The #1116 and #1119 branches each re-add the earlier rows. Their commits are therefore recorded with the original author name, email and date, and each reproduces that pull request's own version of `constants/98a.md` and its new `progress.md` entries. Every row, reference key, link, date, asterisk and contribution note is kept as its contributor submitted it.

Two points of ordering may need a reviewer's attention:

- #1116 edits the closing sentence of the [Tir2026-98a] row. It replaces "Marked `*` pending independent third-party replay." with a link to @willk30's replay on #1037, and it removes the same sentence from the [Tir2026-98a] contribution note. The asterisk is unchanged. This branch applies #1116 as submitted, which is the result a merge of #1074 followed by #1116 would give.
- #1137 had moved the earlier contribution notes into the References section, reordered two progress entries and paraphrased the [Pre2026e] contribution note. None of that is carried here. The layout follows #1119, Thomas Prellberg's note keeps his wording, and only the [Ari2026-98a] row, reference, note and progress entry are new.

The README cell was re-read from current `main` and changes only the 98a lower bound, to the best value in the cluster, $1.56811607689366$\*. A plain cherry-pick of #1074 would also have reverted the neighbouring 97a cell to an older value. That was resolved in favour of `main`, so no other README row changes. The diff against `main` touches only `README.md`, `constants/98a.md` and `progress.md`. All reference keys are distinct, and no other open pull request touches `constants/98a.md`.

`python3 -B scripts/check_pages.py` produced the same output as on `main` (0 errors, 1 warning, 3 notes, all already present).

If this is merged, #1074, #1116, #1119 and #1137 can be closed as superseded. If any earlier contributor would rather keep a separate pull request, this branch can be dropped.

AI assisted with the search, proof, verification code and catalogue entry of [Ari2026-98a] and with preparing this consolidation. The AI-use disclosures of the earlier entries are kept as written in #1074, #1116 and #1119.
