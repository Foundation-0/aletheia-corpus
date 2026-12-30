# Door 44 (ULTRA Frontier Math / Coding Theory): Generalizing Residue-Count + Shifted-Krawtchouk-Moment + Residual-Zero Exact LP Duals to GF(4), GF(5), and GF(2) Linear Codes Against Live `codetables.de`

## Context & High-Value Mandate
In Door 39 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door39_ternary_lp_duals/`), we just proved **485 strict upper-bound reductions** over Markus Grassl's live ternary (`GF(3)`) linear-code table (`codetables.de`), including **100 `N1` strict improvements beyond located prior work** and **4 brand-new exact optimal dimensions $k_3(n,d)$** with both exact rational certificates and explicitly enumerated witness codes.

The breakthrough mechanism in Door 39 was **NOT** ordinary Delsarte LP (which only reproduced known `N0` bounds), but a layered exact-rational algebraic hierarchy:
1. Ordinary Delsarte LP with certified exact rational duals (`Fraction` / `int`).
2. LP with **certified residual zeros** (using Griesmer/projective/residual code nonexistence).
3. **Primal & dual mod-$q$ / divisibility residue counts** coupled to **shifted Krawtchouk moments** ($F(i) = p_{i \bmod m} - \sum_j a_j K_j(i)$).
4. **Constant-weight fiber / Johnson refinements** + **extension / puncturing consequences** + **finite projective/Baer residual leaves**.

Your mission: **multiply this breakthrough across `GF(4)` (quaternary), `GF(5)` (quinary), AND `GF(2)` (binary) linear codes** against Markus Grassl's live `codetables.de` tables!

## Required Steps & Engineering Discipline
1. **Inspect Door 39 First:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door39_ternary_lp_duals/DOOR39_TERNARY_LP_DUALS_REPORT.md`, `verify_door39_ternary_duals.py`, and `search/` to understand the exact certificate schema, fast solver architecture, and verification standards. Reuse ideas and algebra, generalized cleanly to arbitrary prime-power $q$ (and tailored to each field's unique divisibility/projective structure!).
2. **Fetch & Pin Live `codetables.de` Ground Truth (with SHA-256 Receipts):**
   - Fetch live Grassl `codetables.de` upper/lower bound tables for:
     - **`GF(4)`** (quaternary linear codes, e.g., $n \le 130$ or full practical range where open cells live)
     - **`GF(5)`** (quinary linear codes, e.g., $n \le 100$ or full practical range where open cells live)
     - **`GF(2)`** (binary linear codes — focus on open cells where mod-2 / mod-4 / mod-8 divisibility, Ward/Gleason congruences, residual-zero LP, and shifted Krawtchouk moments can bite, e.g. $n \le 128$ or full open table up to $n \le 256$ where LP is fast!)
   - Save compact pinned table snapshots + UTC fetch timestamp + SHA-256 receipts (do NOT save giant bloated HTML trees; store clean parsed CSV/JSON + exact raw-fetch SHA-256).
3. **Exploit Each Field's Deepest Exact Algebraic Invariants (Law 5 + SOP-27):**
   - **`GF(4)` (Quaternary):**
     - Linear codes over $\mathbb{F}_4$ have MacWilliams / Krawtchouk polynomials $K_j^{(4)}(i)$ AND **even/odd weight mod-2 residue counts** (since every codeword $\alpha c$ for $\alpha \in \mathbb{F}_4^\times$ has the same weight, weights appear in multiples of $3$ in the nonzero weight enumerator — i.e., $A_i \equiv 0 \pmod 3$ for every $i \ge 1$!! Wait: check $3 \mid A_i$ and $3 \mid B_j$ AND check $1 + \sum_{i \text{ even}} A_i = 4^k$ or $4^{k-1}$ / $2$-divisibility / Hermitian & projective cap / Baer subgeometry / minihyper residual obstructions!).
     - Even stronger: for linear codes over $\mathbb{F}_q$, every nonzero codeword spans a 1D subspace of size $q-1$, so **$A_i \in (q-1)\mathbb{Z}_{\ge 0}$** AND **$B_j \in (q-1)\mathbb{Z}_{\ge 0}$**! Furthermore, over $\mathbb{F}_4$, any linear code of minimum distance $d$ has a residual code $\mathrm{Res}(C, w)$ of length $n-w$, dimension $\ge k-1$, and distance $\ge d - \lfloor 3w/4 \rfloor$ (or exact Griesmer/residual weight-sum bound), PLUS the **mod-2 weight residue** of a linear code over $\mathbb{F}_4$ satisfies exact subspace-intersection identities (unlike $\mathbb{F}_3$ mod-3, check which exact residue-count / mod-2 / mod-4 / $\mathbb{F}_2$-trace identities hold with 100% mathematical proof over $\mathbb{F}_4$, $\mathbb{F}_5$, and $\mathbb{F}_2$!!).
   - **`GF(5)` (Quinary):**
     - Exact Krawtchouk polynomials $K_j^{(5)}(i)$, $(q-1)=4 \mid A_i$, residual code $\mathrm{Res}(C,w)$ with $d_{\mathrm{res}} \ge d - \lfloor 4w/5 \rfloor$, exact quadratic-residue / projective-point / hyperplane intersection constraints (since $x \mapsto x^2 \bmod 5$ takes only $\{0, 1, 4\}$, every weight $w$ splits by exact Legendre / mod-5 structure via inner products over $\mathbb{F}_5$!), shifted Krawtchouk moments, constant-weight fiber/Johnson bounds, and extension/puncturing!
   - **`GF(2)` (Binary):**
     - Exact Krawtchouk polynomials $K_j^{(2)}(i)$, parity/even-subcode ($R_0 \in \{2^k, 2^{k-1}\}$), **doubly-even / mod-4 residue identities** (for even codes, $A_i$ at $i \equiv 2 \pmod 4$ obeys exact orthogonality / McEliece–Ward divisibility & MacWilliams $B_n$ duality!), exact residual code $\mathrm{Res}(C,w)$ of parameters $[n-w, k-1, \ge d - \lfloor w/2 \rfloor]$ (so if Grassl/proved upper bound forbids $[n-w, k-1, d - \lfloor w/2 \rfloor]$, then **$A_w = 0$ is certified!**), shifted Krawtchouk moments, Simonis/Dodunekov/Brouwer-style extensions, and exact rational Farkas/LP duals!
   - **CRITICAL SOUNDNESS RULE (Law 3):** Every single inequality, residue identity, congruence ($A_i \equiv 0 \pmod{q-1}$), residual-zero deduction, and shifted moment MUST be proved from first principles with ZERO heuristic shortcuts and verified by a **zero-shared-code exact-rational verifier** using ONLY Python `int` and `fractions.Fraction` (ZERO `float` in verification!). If a candidate identity has a counterexample on any small linear code, test it against exhaustive small linear codes FIRST and kill/repair it before using it in any certificate!
4. **Honest Prior-Art & Novelty Audit (`N0` vs `N1`, Law 4):**
   - For every strict improvement over live `codetables.de`, perform a genuine literature/prior-art search (web/arXiv/Kurz/Landjev/Rousseva/Maruta/Bouyukliev/Grassl/Brouwer/Kiermaier/Wassermann/Helleseth/etc. up to Dec 2026) and classify strictly:
     - `N0`: independently reproduced known upper bound (even if `codetables.de` has not yet incorporated it).
     - `N1`: strict improvement over both live `codetables.de` AND all located published/preprint literature.
   - Whenever a proved upper bound meets the pinned `codetables.de` lower bound (closing an open interval $[k_{\mathrm{lo}}, k_{\mathrm{hi}}]$ to an **exact optimal value $k_q(n,d)$**!), construct or verify an **explicit generator matrix witness** (checking exact rank, length, and exact minimum Hamming weight via independent code) so the exact optimal value is 100% self-contained!
5. **Zero-Shared-Code Verifier & Adversarial Mutation Suite (R4 3/3):**
   - Write `verify_door44_gfq_duals.py` using ONLY exact `int` and `fractions.Fraction` (zero floats, zero bare `assert`s, explicit `if ...: raise SystemExit(...)` checks).
   - Must verify:
     - Every dual LP / shifted-moment / residue-count / residual-zero / puncturing / extension certificate in exact arithmetic (no circularity in dependency DAG!).
     - Every exact-value witness generator matrix (rank, distinct codewords, exact minimum distance).
     - Adversarial mutation suite (`>= 9/9` distinct corruption classes: sign flip, dual coeff perturbation, forged residual zero, wrong field $q$, circular dependency, tampered witness distance, etc.) — EVERY mutation MUST be rejected!
   - Pass all 3 R4 modes byte-identically:
     - `python3 -I -B verify_door44_gfq_duals.py`
     - `python3 -I -O -B verify_door44_gfq_duals.py`
     - `python3 -I -B -W error verify_door44_gfq_duals.py`
   - Generate `SHA256SUMS` and confirm `sha256sum -c SHA256SUMS` passes.
6. **SOP-27 Recursive "Why?" Peel & Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door44_gfq_residue_lp_duals/DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md` including:
     - Executive scorecard across `GF(4)`, `GF(5)`, and `GF(2)` (cells examined, strict Grassl reductions, `N0` vs `N1`, exact values established, mechanisms breakdown).
     - Self-contained short proofs of the headline new exact values $k_q(n,d)$ and strongest `N1` reductions.
     - **SOP-27 Why-Peel:** Comparative algebraic anatomy of WHY each prime-power field $q \in \{2, 3, 4, 5\}$ exhibits distinct exact-rational obstructions beyond ordinary Delsarte LP (identifying the bare structural operator: $\mathbb{F}_q^\times$-orbit divisibility $(q-1) \mid A_i$, subfield/norm residue classes, Griesmer-residual zero-support excision, and shifted Krawtchouk moment cones — and where the hardness wall stops!).
     - Clean PR staging manifest for `Foundation-0/quotient-lp-bounds` (zero host paths, zero copyrighted third-party PDFs).

Compute budget: take full advantage of local CPU (use bounded parallelism, e.g. `<= 4` worker processes, watching RAM `< 4 GiB` since sibling workers are running!) and exact rational/integer solvers (scipy/HiGHS + exact rational reconstruction & Farkas repair, or exact LP/C++ helper if helpful). Target real, airtight, headline-worthy exact coding-theory breakthroughs across `GF(4)`, `GF(5)`, and `GF(2)`!
