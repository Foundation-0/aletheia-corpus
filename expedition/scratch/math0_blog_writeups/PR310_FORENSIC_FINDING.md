# PR310 forensic finding: origin of O(eps^{1/3} N^2) edit distance (Post 1)
## 1. Origin of the claim
- Post 1 (`math0_blog_writeups/01-odd-girth-bipartite-deletion-k3-k4-k5.md:101`): "changing O(ε^{1/3}N²) edges". Line 99 gives C_7=650, C_9=2942.
- Source named in `PROMPT_POST1_ODD_GIRTH.md:16,26`: `scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.md`.
  That file has the claim at lines 15 and 116, and the statement as Corollary 2 (lines 397-412, ed(G) <= K_n eps^{1/3} N^2).
  Its proof is the Chebyshev + shortest-odd-cycle argument (lines 412-463), and line 463 says the exponent 1/3 is not optimal.
- Provenance of that proof: `PROMPT_WAVE4_FINAL_FIX.md:13` (P1.1) and `V2_FINAL_AUDIT_ASTRA.md:86` (a supplied proof). `V2_AUDIT_PAPER_ASTRA.md:39` has an earlier draft.
- The paper cites PR310 commit 92341fd1 (paper.md:100, 662) only for the certificates and the 650/2942 constants, not for edit distance.
## 2. Is there a complete proof?
- In the PR310 repo: NO. `studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md` (commit 92341fd1) marks it OPEN:
  - L32 status table: "Near-equality forces small edit distance to a blow-up | OPEN".
  - L263: "**Not proved.** That near-equality gives small edit distance to a balanced blow-up. The mean-square bound alone does not show this. [OPEN]"
  - L381 and L403 (question 3) list it as an open falsifier.
- The only proof in our tree is the scratch paper.md Corollary 2 (n=7, 9) at lines 397-463.
  It was not shipped in PR310 and is not linked from the repo. The report in the PR contradicts it.
  I did NOT verify its correctness. The audit trail is V2_FINAL_AUDIT_ASTRA.md and the V2_SIGNOFF_* prompts in `b3_erdos23_girth7_cascade/`.
- Post 1 line 101 therefore asserts something the cited public artifact (PR310) lists as OPEN.
  Post 1 also gives no link to a proof. `PR310_PEER_REQUEST.md:19` already flags this.
## 3. What the report PROVES (REPORT_GIRTH9_AND_STABILITY.md §3.3, L252-263)
> If `D_2 = (1 - eps) N^2/n^2`, then averaging over vertices gives
> - `n = 7`: `E(deg/N - 2/7)^2 <= 650 eps`
> - `n = 9`: `E(deg/N - 2/9)^2 <= 2942 eps`
> [PROVED-EXACT] The constants come from exact linear solves and are rounded up. No optimality is claimed.
- 650 and 2942 bound the vertex-average of (deg/N - 2/n)^2, a mean square about the TARGET 2/n (not about the actual mean).
- Table at L160: "Constant for the mean square of deg/N - 2/n | 650 | 2942".
- Also proved (L234): for n=7, 9 and N>=1, D_2 = N^2/n^2 iff G is a balanced C_n blow-up [PROVED-EXACT for regularity, WRITTEN for the rest].
- Not proved (L32-34): edit-distance stability, odd girth >= 11 (N^2/121), triangle-free (N^2/25, Erdos #23).
## 4. Verdict
- The O(eps^{1/3} N^2) claim originates in scratch paper.md Cor. 2. It is not in the PR310 report, which marks it OPEN.
- Fix before merging Post 1: either (a) link or ship the Cor. 2 proof and update the report (L32, L263, L381, L403), or (b) soften Post 1 L101 to the proved degree mean-square result and call edit distance open.
- Not checked: PR #309, #311, #312 contents (no `gh`/network use). I searched only local branches/worktrees and scratch.
