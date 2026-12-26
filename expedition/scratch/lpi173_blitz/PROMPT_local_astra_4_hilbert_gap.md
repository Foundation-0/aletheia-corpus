# Local GPT-6.3 Astra (`xhigh`) Frontier Strike #4: Complete the Finite Hilbert-Book Gap $r \in [8, 36]$ & Exact Small-Rank Spectrum $n_{\min}(r)$

You are running locally on Linux with full access to Lean 4.36.0 (`lean`, `leanchecker`), Python 3 (`python3 -I -B`), and `git`.

## Context (Coordinate cleanly — ZERO duplication!)
- In `Foundation-0/math0#203` we proved $n_{\min}(1..7) = (11, 14, 16, 19, 20, 22, 24)$.
- In `Foundation-0/math0#212` we proved $n_{\min}(r) = 2r + 3$ for all $r \ge 1369$.
- Right now another worker (`neon-verify-hilbert-37`) is verifying the universal zero-axiom obstruction $n \ge \max(9, 2r+3)$ ($n(r-1) > 2r^2$) and formalizing the rank-$37$ analytic construction ($n_{\min}(r) = 2r+3$ for $r \ge 37$ — you may inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w4_hilbert_book_close_2r_gap/PART1_LEAN.md` & `PART2_PYTHON.md` as read-only reference!).

## Your Mission: ANNIHILATE THE LAST FINITE GAP $r \in [8, 36]$!
Recall the Hilbert-Book matrix problem: find the minimum $n = n_{\min}(r)$ such that there exists $A \in \mathbb{Z}_{\ge 0}^{n\times r}$ and $D > 0$ with:
1. Row norm bound: $\sum_{j=1}^r A_{ij}^2 \le D^2$ for every row $i \in \{1,\dots,n\}$;
2. Strict positive definiteness of the cone/book quadratic form: $\|Ax - t\mathbf{1}\|^2 > 2 D^2 \|x\|^2$ for every $(x, t) \in \mathbb{R}^r \times \mathbb{R} \setminus \{(0,0)\}$ (equivalently, $M = A^\top A - \frac{1}{n}(A^\top \mathbf{1})(A^\top \mathbf{1})^\top - 2D^2 I_r \succ 0$, or check exact definition in `cloud2_w4` / `math0#212`!).
3. **Target:**
   - Construct EXPLICIT integer matrices $A \in \mathbb{Z}_{\ge 0}^{(2r+3)\times r}$ (with exact rational Cholesky / Sylvester / Gershgorin / three-moment certificates!) proving **$n_{\min}(r) = 2r + 3$ for ALL $r$ down as far as possible into $[8, 36]$** (can you close **EVERY SINGLE RANK $r \in [10, 36]$**, or even down to $r = 8$ / $r = 9$, and find the **EXACT LAST RANK $r^*$ where $n_{\min}(r) > 2r + 3$**, computing $n_{\min}(r)$ EXACTLY for every exception?!).
   - If you close ALL remaining ranks $r \in [r^*, 36]$ with explicit verified certificates AND prove exact $n_{\min}(r)$ for every $r < r^*$, **TOGETHER WITH `#203` + `#212` + `r >= 37`, WE HAVE COMPLETELY DETERMINED $n_{\min}(r)$ FOR EVERY SINGLE INTEGER $r \ge 1$ IN ALL OF MATHEMATICS!!**

## Strict Verification & Local PR Staging (DO NOT PUSH!)
1. Formalize EVERY explicit matrix witness + exact positive-definiteness proof (e.g., exact integer LDL^T / Sylvester leading principal minors / block-circulant Schur complement!) in **Pure-`Init` Lean 4.36.0** (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, axioms `⊆ [propext, Classical.choice, Quot.sound]`).
2. Write an independent exact-integer/rational Python oracle (`0` bare `assert`s, `0` floats, verifying every row norm + exact Sylvester minors + negative controls!) passing `3x R4`.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for clean external prose (ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `Co-Authored-By`).
4. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_astra_hilbert_small_ranks`, create branch `feat/hilbert-book-small-ranks-closure`, place under `studies/hilbert-book-small-ranks-closure/` (ZERO `.olean` files!), commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_4_hilbert_gap/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}` (`FINDINGS.md` <=25L).
