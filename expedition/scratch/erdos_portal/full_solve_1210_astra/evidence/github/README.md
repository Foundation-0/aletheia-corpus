## GitHub audit on 18 December 2026 UTC

The [registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml#L22973-L22989) records #1210 as open. [PR 3809](https://github.com/google-deepmind/formal-conjectures/pull/3809) added the [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/cf95275ab9c511809aadb90ee53855a2c9054188/FormalConjectures/ErdosProblems/1210.lean#L41-L59). Both statements retain proof placeholders. The [0thernes mirror](https://github.com/0thernes/unsolved-mathematics/blob/1f3669f35e1a3f1a99afff784d5196c59b3c6519/data/external/lefttosolve/items/erdos-problems.jsonl#L413-L414) also lists both as open. The corresponding file in the 0thernes fork has the same Git blob ID as upstream.

No complete solution surfaced in the following checks.

* [Humanfia](https://github.com/humanfia/math) has no 1210 string in its README. The 680-entry public [Erdős subtree](https://github.com/humanfia/math/tree/main/erdos) contains projects for #197 and #352.
* The [1337 catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md) and paths on main and research yielded no 1210 string. The single such line in [search aliases](https://github.com/1337isnot1337/solved-conjectures/blob/main/site/search-aliases.json#L23) refers to an unrelated arXiv ID.
* The 195 public [0thernes repository names](https://github.com/0thernes?tab=repositories) contain no 1210. Four selected recursive trees only produced the forked statement as a matching path.
* [Search records](github.json) give the targeted indexed code, issue and PR queries. The only PR returned for the number adds the problem statements. The unrelated issue hit cites arXiv 1210.6335. Thematic PR hits concern #257 and #783.

[Tree records](trees.json) include access times, Git IDs, API response hashes, path counts and truncation flags. Rerun with `timeout -k 5 120 python3 -IB check_trees.py`. Default branches, search indices, API serialization and mutable refs can change. The checks cover the specified files, paths and queries, with no exhaustive claim about alternative names, unindexed or private material, all file contents, other branches or later work.
