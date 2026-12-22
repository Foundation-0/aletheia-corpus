# Verify & Ship Corollary 2 (`O(eps^{1/3} N^2)` Edit-Distance Stability for `n = 7, 9`) to `Foundation-0/math0` PR #310

A peer comment on `Foundation-0/math0` PR #310 (`https://github.com/Foundation-0/math0/pull/310#issuecomment-7951996587`, branch `study/erdos23-girth9-and-why-peels`) flagged an inconsistency between Blog Post 1 (PR #312/#313, which states that near equality `G` can be turned into a balanced `C_n` blow-up by changing `O(eps^{1/3} N^2)` edges for `n = 7, 9`) and `studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md` (which currently marks edit-distance stability `[OPEN]` at lines 32, 263, 381, and 403).

The proof of Corollary 2 ALREADY exists locally in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.md` (lines 397-463)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_FINAL_AUDIT_ASTRA.md` (lines 78-160)

## Task (Strict Zero-Handwaving Math + Clean Ship)
1. Read `paper.md` lines 390-470 and `V2_FINAL_AUDIT_ASTRA.md` lines 78-160 in full.
2. Perform a **hostile, line-by-line mathematical audit** of Corollary 2 for BOTH `n = 7` and `n = 9`:
   - Check EVERY inequality and edge case: small `N`, large `eps` trivial bound (`ed(G) <= N^2`), `N mod n != 0` class-size rounding (`floor(N/n)` vs `ceil(N/n)`), why `H = G - B` cannot be bipartite when `eps` is below an explicit threshold `eps_0(n)`, why the shortest odd cycle `C_ell` in `H` MUST have length `ell = n` (and exact neighborhood-disjointness / `<= 2` neighbors per vertex on `C_ell`!), why the neighborhood partition of `H` around `C_n` leaves at most `O(eps^{1/3} N^2)` bad/missing/extra edges, and why rebalancing the `n` classes to differ by at most 1 costs at most `O(eps^{1/3} N^2)` edges!
   - Write down an explicit valid constant `K_n` (or clean explicit elementary bound with every single constant checked — no hidden `o(1)` traps or unverified claims!).
   - If you find ANY gap in `paper.md`'s proof, either **repair it into a 100% self-contained, airtight elementary proof**, OR if there is a genuine unfixable mathematical obstruction, STOP before pushing and report `OBSTRUCTION` in `RECEIPT_PR310_SHIP.md`!
3. **IF 100% AIRTIGHT:**
   - Create a temporary git worktree of `[REDACTED_SECRET:unix_home_path]/Projects/math0` at `/tmp/math0-pr310-cor2` on branch `study/erdos23-girth9-and-why-peels` (NEVER touch `[REDACTED_SECRET:unix_home_path]/Projects/math0`'s main checkout!). Make sure you pull/sync with `origin/study/erdos23-girth9-and-why-peels` first.
   - Edit `studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md` to:
     - Add the complete, self-contained, line-by-line proof of Corollary 2 (`ed(G) <= K_n * eps^{1/3} N^2` for `n = 7` and `n = 9`) directly in Section 3.3 (replacing the `[OPEN]` note at line 263), clearly noting that the `1/3` exponent is proved while improving the exponent to `1/2` (or linear) remains open.
     - Update the status table (around line 32), the summary/falsifier line (around line 381), and question 3 (around line 403) so the entire report is 100% internally consistent!
   - Check `apros` public hygiene on the edited file: ZERO em dashes (`U+2014`) or en dashes (`U+2013`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`), ZERO `__pycache__`.
   - Commit cleanly to `study/erdos23-girth9-and-why-peels` and push to `origin/study/erdos23-girth9-and-why-peels`.
   - Remove the temporary worktree cleanly (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/math0-pr310-cor2`).
   - Post a concise, helpful, `apros`-clean reply comment on `Foundation-0/math0` PR #310 (`gh pr comment 310 --repo Foundation-0/math0 --body ...`) choosing **Option 1**: linking directly to the pushed commit SHA and updated Section 3.3 of `REPORT_GIRTH9_AND_STABILITY.md`, summarizing the 4-step proof structure (Chebyshev bad-vertex deletion + shortest odd cycle of length `n` + twin-class partition + class rebalancing) and noting that all four locations in the report are now updated while sharpening the `1/3` exponent remains open.
4. Write `RECEIPT_PR310_SHIP.md` (`<=25` lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/` with: verdict (`SHIPPED` or `OBSTRUCTION`), audited proof summary & explicit constants `K_7, K_9`, pushed commit SHA, PR #310 comment URL, and hygiene verification.
