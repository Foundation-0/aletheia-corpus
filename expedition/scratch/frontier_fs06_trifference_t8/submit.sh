set -euo pipefail
grep -q "status=PASS" "$W"/fresh-audit.log
grep -q "r4_scripts_passed: 1" "$W"/fresh-audit.log
test "$(grep -c PASS "$W"/fresh-tests.log)" = 3
cd "$M"
gh pr create --repo Foundation-0/math0 --base main --head feat/trifference-t8-exact --title "Certify T(8) = 20 by joining two punctures of a trifferent code" --body-file - <<'EOF' | tee "$W"/pr-url
Two seven-word deletions in a hypothetical 21-set leave two fourteen-word codes. The useful constraint is that they have to agree on the same ten to thirteen words in six coordinates. Choosing a largest intersection lets us start with those words, join the two extensions, and test the last cell exactly.

This closes the remaining case in #145. [Sascha Kurz](https://arxiv.org/abs/2310.13563) already determined the values at seven, eight and nine. This study gives an independent replay through eight. It checks all 1,140 triples of the twenty-word witness, reconstructs the unbalanced exclusion, and covers all 25 balanced transition types. None of the 295,503 searches reaching the last cell completes.

The moment argument gives $F\le373/162+3(5/6)^n$ without partitioning. Resolving the second-shell supports improves the earlier $190/81$ coefficient with the same error. The partition estimate remains $2+o(1)$. At nine the verifier checks 27 words and credits the matching upper bound to Kurz.

The package is in `studies/trifference-t8-exact`. Its single Python script compiles the embedded C++20 search in a temporary directory. Both use standard libraries only. All three isolated modes reproduced identical certificate bytes locally and in a fresh clone. The five manifest entries, audit and safety checks passed. Four mutations were rejected.

Related to #54.
EOF
