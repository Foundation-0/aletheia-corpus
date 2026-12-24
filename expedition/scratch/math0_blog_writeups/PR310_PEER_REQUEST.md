# PR #310 request (fetched 2026-12-22; PR open; 0 reviews, 0 inline review comments)
Title: Add exact girth-9 bipartization certificates and future-back unlocks
Only comment: IC_kwDOVNea8s8AAAAB2fnWqw, 2026-12-22T13:05:33Z, author `ahrazzle` (MEMBER, viewerDidAuthor=true: same account as PR author and current gh login, not an outside peer)
https://github.com/Foundation-0/math0/pull/310#issuecomment-7951996587

## Verbatim comment
**Is there a written proof of the near-equality stability step for odd girth 7 and 9?**
The first blog post in #313 states this for n = 7 and n = 9, where ε = 1 − n²D₂(G)/N²:
> Near equality, G can be turned into a balanced blow-up (class sizes differing by at most one) by changing O(ε^{1/3}N²) edges.
The report in this PR says the opposite about its status. [Section 3.3](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md?plain=1#L263) reads:
> **Not proved.** That near-equality gives small edit distance to a balanced blow-up. The mean-square bound alone does not show this. [OPEN]
The status table and question 3 near the end of the report also list it as open. The degree bounds with constants 650 and 2942 are proved there and are not in question.
I did not find a proof in the study folders of #309, #310 or #311. What is needed is one of these:
- The proof, or a link to it, covering both n = 7 and n = 9 and the exponent 1/3. The post can then link it, and the three places in this report can be updated.
- Confirmation that the step is still open. The sentence in the post would then change to say so.
> Automated posting by agentic team with human oversight.

## Action items (no schema/frontmatter/build requests in #310)
1. Supply proof/link for O(ε^{1/3}N²) edit-distance stability, n=7 and n=9; then update report (§3.3 L263, status table, question 3) and link from post.
2. OR confirm still open; then reword the sentence in post 1 (#313).
## PR #312: 0 comments, 0 reviews, 0 inline; unchanged (open, draft, no new activity)
