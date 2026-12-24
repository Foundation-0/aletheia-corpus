# FINDINGS — Towell's 4th Conjecture Infinite Subfamily ($R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1$)

- **Verdict:** `VERIFIED_PASS` | **`LPI174_ESCALATE: YES`**
- **Main Result:** For all $t \ge 3$ and $k = 4t - 1$, $R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1 = (k^2 + 4k + 7)/4$ for pairwise distinct monochromatic $x + y = z + kw$. Sharp avoiding colouring on $[1, 4t^2 + 2t]$ has red set $[1, 2t] \cup \{4t - 1, 8t - 2\}$ (`lower`); forcing upper bound on $[1, 4t^2 + 2t + 1]$ uses 66 parametric equations over 21 affine points (`upper`, `sharp`). Settles the $k \equiv 3 \pmod 4$ infinite subfamily of Towell's fourth conjecture (DOI `10.5281/zenodo.19154853`).
- **SOP-27 Peel (`verified/SOP27_PEEL.md`):** Blue distinct pairs need $z + kw \ge 8t^2 + 4t + 1$ while red's gap $(k, 2k)$ blocks $w \in \{1, 2\}$ via distinctness collisions. Cutoff $t \ge 3$ is sharp: exact search confirms $R_2^{\neq}(7) = 22 > 21$ (avoiding red $\{1,2,3,4,7,21\}$). Complementary $k = 4t + 1$ admits the identical avoiding colouring $[1, 2t + 1] \cup \{k, 2k\}$ on $[1, 4t^2 + 6t + 2]$; exact search gives $R_2^{\neq}(5) = 14 > 13$ and $R_2^{\neq}(9) = 31$ (sharp at $t = 2$).
- **Lean 4.36.0 Receipts (`TowellDistinctRado4tMinus1.lean`):** `lean -DwarningAsError=true` PASS (`27.25s`), `leanchecker -v` PASS (`6.47s`), `leanchecker --fresh` PASS (`60.49s`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; all 3 public theorems (`lower`, `upper`, `sharp`) strictly `[propext, Classical.choice, Quot.sound]`.
- **Python `3x R4` Receipts (`verify_towell_rado_4t1.py`):** AST `0` `Assert`, `0` floats/`Div`; `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `PASS: 6 thresholds, 12 extensions, k=7 exception` (×3 per run; $t = 3\dots 8$ lower/upper, 12 endpoint extensions, $k = 7$ exception).
- **Local PR Stage (NOT Pushed):** `/tmp/pr_math0_towell_rado_4t1`, branch `feat/towell-fourth-conjecture-4t-minus-1`, dir `studies/towell-distinct-rado-4t-minus-1/`, commit `d1eb6f398e468efeb1287cbe880ea441f436aea3`, Author/Committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `0` leak hits, `0` `.olean` tracked, `HEADLINER_ENTRY.json` `check_records` `[]` errors.
- **SHA-256 Hashes:**
  - `TowellDistinctRado4tMinus1.lean`: `0b2f358460afc083b611c12a838a5fcf19b2250ac1e73f35c7bcdfa9ad6cf00b`
  - `verify_towell_rado_4t1.py`: `d9052c43a00d4154c45c4808fe434e231fdec43a2aa7d2cd9446a268e9208a5e`
  - `SOP27_PEEL.md`: `15599cc89c1abd9c41417199ade59a2b586776fb32e896f78820d214e14ba49e`
  - `PR_BODY.md`: `a76f25776f73bb29b7f67e2a7066294f1ffe25efa1428d94e81499a5ef374e78`
  - `HEADLINER_ENTRY.json`: `1c518ca30da92cc4cfc220103bd82e1586701c9c914dca57096b27f9cafebd00`
  - `README.md`: `0335243ca4293a6319d27453c8a21bf1caac8922364661a2cf66baccbba2b355`
