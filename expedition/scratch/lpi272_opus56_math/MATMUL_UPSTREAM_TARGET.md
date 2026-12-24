# MATMUL upstream target, scout 2026-12-21

## Result: no repo satisfies all three conditions
Checked 200 1337isnot1337 repos, 500 ahrazzle PRs, ahrazzle commits and issue comments. No matrix multiplication repo owned or forked by 1337isnot1337 has any ahrazzle PR, commit or comment.

## Candidate A, the real matmul repo, no ahrazzle link
https://github.com/1337isnot1337/matrix-mult-bounds (not a fork, no LICENSE file, only fork is therealamitp/matrix-mult-bounds)
193 commits all by 1337isnot1337, 246 PRs all self authored or dependabot, Python only, 0 Lean files, 0 nnz hits, no explicit scheme tables, no flip graph search. ahrazzle involvement: 0 PRs, 0 commits, 0 comments.

## Candidate B, the repo where both names actually meet, wrong problem
https://github.com/CrocSwap/integer-mult-bounds (Apache-2.0), forked by 1337isnot1337 with 443 commits and 292 PRs. Subject is integer multiplication (kappa), not matrix multiplication.
ahrazzle prior PRs, 8 total plus 6 commits:
#5350 merged 2026-10-23, compress final #4610 scalar word by 151 ADDs per orientation, +3338
#5349 merged 2026-10-23, audit #5270, exact counterexample to the physical-reference/controller binding, +1336
#5385 merged 2026-10-24, correct the #5270 reference transcription at gate level, +1273
#7540 merged 2026-11-29, independent forward replay and mutation controls for words 7000 and 6030, +1566
#7543 merged 2026-11-29, classify integer-shift cubic repairs at odd S and certify twenty general-frame arities, +10164
#5386 open, follow-up to #5350, register scalar package for CI replay, +69
#464 and #469 closed unmerged, conditional kappa claims on #450's word

## Candidate C, canonical Lean matmul repo, no 1337isnot1337 link
https://github.com/thomasahle/matrix-multiplication (Apache-2.0, Lean 4 with Mathlib, 0 ahrazzle PRs)
Already proves rank <2,2,2> = 7 and Strassen R<2,2,2> <= 7 from a kernel checked integer table, plus Laderman, slice rank and Koszul bounds.

## Already exists versus genuinely new
139 support is public already in arbenson/fast-matmul at codegen/algorithms/smirnov333-23-139, so it is not a discovery.
New from LPI-272C_astra:
zero import Lean 4 file, no Mathlib, proving R(2,2,2)=7, R(2,2,1)=4 and 20p <= 6r over Z and F2, 22 guarded axiom checks
certified 144 to 140 to 139 shear path with support tables for 221, 222, 223, 233, 333
576 vertex flip component exhaustion plus basis minimization, giving 139 optimal inside that component
Against A: Lean, scheme tables, support optimization and flip graph work are all absent there.
Against C: support and nnz minimization and flip graph exhaustion are absent (0 nnz hits); the rank 7 theorem is not new.

## Recommended shape
1. Do not claim 139 as a record. Frame the work as certification plus component optimality.
2. A scheme below 139 inside our flip component is impossible by our own exhaustion, so any sparser record needs a different scheme family or border rank first.
3. Best first PR: 1337isnot1337/matrix-mult-bounds, a self contained lean/ and research/ package with verifier and receipts, since that repo has no Lean and no scheme tables. Ask about the missing LICENSE first.
4. Second option: thomasahle/matrix-multiplication for the support and flip graph layer, which needs a Mathlib port of the zero import file.
5. Do not PR CrocSwap/integer-mult-bounds, it is the wrong problem despite the ahrazzle history.
