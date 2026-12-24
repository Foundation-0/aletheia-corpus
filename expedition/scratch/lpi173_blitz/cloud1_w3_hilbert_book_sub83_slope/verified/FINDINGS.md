# FINDINGS — Hilbert-Book Eventual Exact Slope 2 ($n_{\min}(r) = 2r + 3$)

- **Verdict:** `VERIFIED_PASS` | **`LPI174_ESCALATE: YES`**
- **Main Result:** For every $r \ge 1369$, with $R = \lfloor\sqrt{r}\rfloor + 2$, $d = 32 R^2 r^2$, $C = R r^2 d$, $D = R C$, the $(2r+3)\times r$ matrix stacking $D I_r$, $M_{ij} = (D+1)\delta_{ij} + 2(i-j)^2 - 2$, and $(C+dj,\; C+dj^2,\; C-d(j+j^2))$ has nonnegative entries, row squared norms $\le D^2$, and $\|Ax - t\mathbf{1}\|^2 \ge (2D^2 + 2D - 12)\|x\|^2 + 2t^2$. With `Foundation-0/math0#203` (`feasibleDim_of_rows`, `feasible_lower_bounds`: $n_{\min}(r) > 2r + 2$ for $r \ge 12$), this fixes $n_{\min}(r) = 2r + 3$ for all $r \ge 1369$.
- **SOP-27 Peel (`verified/SOP27_PEEL.md`):** $(i-j)^2$ has rank $3$, confining the defect of $M$ to $(S, T, U)$. `#203`'s lower barrier $2r + \frac{2r}{r - 2\sqrt{r} - 1}$ allows $2r+3$ starting at $r = 42$ (forcing $n_{\min}(r) \ge 2r+4$ on $12 \le r \le 41$), identical to the opening of the 3-row window $2/(\sqrt{6r+3}-3) < C/D \le 1/\sqrt{r}$. Verbatim $R = \lfloor\sqrt{r}\rfloor + 2$ passes Sylvester Schur at $r = 140$; tight rational $C/D \approx 1/\sqrt{r}$ passes at $r = 42$ (fails at $41$).
- **Lean 4.36.0 Receipts (`HilbertBookExactSlope2.lean`):** `lean -DwarningAsError=true` PASS (`4.71s`), `leanchecker -v` PASS (`2.74s`), `leanchecker --fresh` PASS (`64.25s`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; all 5 public theorems (`step`, `bulk`, `finish`, `sqUp`, `strike`) strictly `[propext, Classical.choice, Quot.sound]`.
- **Python `3x R4` Receipts (`verify_hilbert_book_slope2.py`):** AST `0` `Assert`, `0` floats/`Div`; `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `PASS 48632 ranks, 10 rejections` ($r = 1369\dots 50000$, 10/10 negative controls rejected).
- **Local PR Stage (NOT Pushed):** `/tmp/pr_math0_hilbert_book_slope2`, branch `feat/hilbert-book-eventual-exact-slope-2`, dir `studies/hilbert-book-exact-slope-2/`, commit `0e8fd002260afc8599cd12afc7c4e14f17d7191b`, Author/Committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `0` leak hits, `0` `.olean` tracked, `HEADLINER_ENTRY.json` `check_records` `[]` errors.
- **SHA-256 Hashes:**
  - `HilbertBookExactSlope2.lean`: `a27d87852afe933f75b47c598cc11689d2e750b29b83c3f269ab838f77000b32`
  - `verify_hilbert_book_slope2.py`: `92862dc0dce2a514cad0eae55eefd43131d51deb59abd3f57abc198a5863a1ac`
  - `SOP27_PEEL.md`: `1b9804ba33b9e0808c6820584d0e7d620648f88a26cd3a7479e6c6df4b70e156`
  - `PR_BODY.md`: `685ff3473764971e5d7f98d06cbf46d3db435f8009c1f53dbba969d225bb368c`
  - `HEADLINER_ENTRY.json`: `59f4962fba2c7ff7fb6e060ed3cf122c20fa897eca4f344458475c6833830ad2`
  - `README.md`: `2b3317c07be45b9e82009753752b8a7d28c934019cfa442f74abd553242470bc`
