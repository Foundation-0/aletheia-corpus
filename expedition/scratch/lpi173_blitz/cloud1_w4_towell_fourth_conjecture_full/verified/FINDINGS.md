# FINDINGS — Towell's Fourth Conjecture $k = 4t + 1$ ($t \ge 2$), Completing Every Odd $k \ge 9$

- **Verdict:** `VERIFIED_PASS` | **`LPI174_ESCALATE: YES`**
- **Main Result:** For every $t \ge 2$ and $k = 4t + 1$, $R_2^{\neq}(4t + 1) = 4t^2 + 6t + 3 = (k^2 + 4k + 7)/4$. Combined with the companion $k = 4t - 1$ ($t \ge 3$) study (`studies/towell-distinct-rado-4t-minus-1`), this establishes $R_2^{\neq}(k) = (k^2 + 4k + 7)/4$ for **every odd integer $k \ge 9$** (sharp cutoff $t_0 = 2$ since `thresholdControl` proves `paintFive` avoids $[1, 13]$ and $R_2^{\neq}(5) = 14$).
- **SOP-27 Peel (`verified/SOP27_PEEL.md`):** Blue ceiling $(N - 1) + N = (2t + 3) + (4t + 1)(2t + 2)$ fixes $N = m^2 + m + 1$; at $N$, 23 parametric coordinates carry a minimally 2-colour-UNSAT 66-equation core (all 66 single-edge deletions colourable; 49-leaf colour-symmetric DPLL refutation). Labels project to 17 distinct integers at $t = 2$, 22 at $t = 3$, and 23 for $t \ge 4$ with zero intra-edge collisions. Remaining wall: even $k$ ($R_2^{\neq}(2, 4, 6) = 10, 14, 20$).
- **Lean 4.36.0 Receipts (`TowellDistinctRado4tPlus1.lean`):** Pure `Init` (replaced slow `grind (splits := 512)` in `force` with colour-symmetric 49-leaf DPLL proof, zero theorem weakening); `lean -DwarningAsError=true` PASS (`6.97s`), `leanchecker -v` PASS (`4.13s`), `leanchecker --fresh` PASS (`57.98s`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; all 10 public theorems (`monoCases`, `force`, `liftEdge`, `upperShift`, `redImpossible`, `blueImpossible`, `lowerGeneral`, `exactShift`, `exactOne`, `thresholdControl`) strictly `⊆ [propext, Classical.choice, Quot.sound]`.
- **Python `3x R4` Receipts (`verify_towell_rado_4tplus1.py`):** AST `0` `Assert`, `0` floats/`Div`; `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `PASS` (66/66 edge-deletion negative controls, universal Newton positivity, $t \in [2, 1001] \cup \{10^{100}\}$, exact SAT $k \in \{3, 5, 7, 9, 11, 13\}$).
- **Local PR Stage (NOT Pushed):** `/tmp/pr_math0_towell_rado_4tplus1`, branch `feat/towell-fourth-conjecture-4t-plus-1`, dir `studies/towell-distinct-rado-4t-plus-1/`, commit `9e0ffc54728edcb784924a129aed8510f23eaf72`, Author/Committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `0` leak hits, `0` `.olean` tracked, `build_site.check_records` `[]` errors.
- **SHA-256 Hashes:**
  - `TowellDistinctRado4tPlus1.lean`: `3a1feb68b547b2938a355824aaecff21dd4fa2f82224d00412c2e4f45d35be57`
  - `verify_towell_rado_4tplus1.py`: `f09a2fe74f1246ef40da55735183f70d75acd39e8372691acddef847a6a58107`
  - `SOP27_PEEL.md`: `45e964dfd395d6a0b8fbd117ce31d53edb2bdb1caeabde77ffd7e0ef6185025f`
  - `PR_BODY.md`: `890ad57ac4ac5f3f0f6b2077785bedd259488d9daea62213da5417e28051b72b`
  - `HEADLINER_ENTRY.json`: `8241d76e8c0eb3bde0e6986aac1a08e2c1498e91f9b028608401a8a4d58bbe05`
  - `README.md`: `3bb32438f9443eabab1febf7f616d78312419777c22646ecb729fc4208a51aa8`
