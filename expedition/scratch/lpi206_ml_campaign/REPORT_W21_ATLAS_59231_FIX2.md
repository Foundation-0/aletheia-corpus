VERDICT: READY FOR ASTRA RE-VERIFY (not pushed)

Local HEAD: a73df1ccb0863eb21c48ef7fa5017a9d225ccb0c (amended 7bc72f6ffac3, same subject; base upstream/main 696b1189bef6; 4 commits, all author and committer Ahraz Arifuddin). Tree clean. Remote branch not updated.

Fixes
- Blocking 1: ErdosPowerfulBlocksFromAbc.lean module doc (lines 52-56) and kFullPart_radical_bound doc (lines 255-258) now cite de Weger and van de Woestijne (not read; unverified) only for r = 2, Q_2(N)rad(N)^2 <= N^2, and for two consecutive factors (935.lean:63-65, 367.lean:206-209). The general B_r(N)^(r-1) rad(N)^r <= N^r is marked derived here. The 367 two-factor doc (line ~325) already matched 367.lean:206-209 and is unchanged.
- Blocking 2: erdos_393.variants.luca doc (ErdosFactorialWidthFromAbc.lean:165-178) states Luca's result for fixed P in Z[x] of degree at least 2, notes P(x) = x gives a solution for every n, attributes the width corollary to the erdosproblems.com remark via Formal Conjectures, and keeps the endpoint proof as derived here.
- Commit message updated to match the narrowed credits.
- Draft: summary separates product of parts (367) from part of a product (935) and requires at least two distinct positive factors (393); adapted material restricted to statements plus 393 definitions and elementary proofs at lines 121 to 147; SHA claim limited to adapted material; 16 direct KFull importers (14 existing, block module, KFull test); axioms line covers 14 theorems + 3 lemmas + 4 core lemmas; AbcGap uses habc.finite, Erdős module docs explain equivalence; credits narrowed as in the Lean.
- Draft also split into shorter paragraphs and loose lists to clear the A8 paragraph-length warnings, 3 of which were there before these edits. Graph: line still first, all four Place: lines still plain top-level lines.

Receipts (all after the final edit)
- lake build of both Erdős modules + both tests: rc=0, 0 errors, 0 warnings.
- lake build of AbcConjecture, AbcGap, KFull, both Erdős modules, 3 tests and all 16 direct KFull importers: rc=0, 0 errors. 4 long-line warnings only in untouched ErdosProblem1107Wanted, ErdosProblem364StrongWanted and ErdosProblem366Wanted (2); 0 in touched files.
- #print axioms on 21 decls (9 thm + 2 lemma blocks, 5 thm + 1 lemma width, abcConjecture_iff_finite, abc_gap_bound, kFullPart_factorization, powerfulPart_factorization): rc=0, all [propext, Classical.choice, Quot.sound]. Public counts by grep: 14 theorems, 3 lemmas.
- scripts/check.sh preflight (GIT_AUTHOR_*/GIT_COMMITTER_* unset): rc=0, 0 FAIL/ERROR lines.
- scripts/graph/fragments.py check --base upstream/main: rc=0, 0 problems.
- check_quoted_passages.py --enforce --base upstream/main: rc=0, no new quoted passage in 7 changed files.
- check_public_references.py (full SHAs, final title/body/branch): rc=0, findings [], 4 commits, 9 files.
- verify_apros_gate.py --dupes on draft: rc=0, 0 failures, 0 warnings. Em dashes 0, CLA 0, /home/ 0, internal IDs 0. Draft sha256 prefix 9dc3ba7391aef7c9.
- Shared files: cmp rc=0 against atlas-clean-59229 and atlas-clean-59233 for AbcConjecture.lean, chan2023powerful.bib, granville2002abc.bib; one sha256 per file across the three trees; untouched by the amended commit.

Path note: the apros gate is not at ~/.agents/skills/apros/scripts/ (rc=2, missing file). I used ~/Projects/expedition/scripts/verify_apros_gate.py, the path apros SKILL.md names.
Logs: /tmp/fix2_59231/ (build.log, build_final.log, axioms.log, preflight.log, fragments.log, quoted.log, pubrefs.log, apros.log, meta.json).
