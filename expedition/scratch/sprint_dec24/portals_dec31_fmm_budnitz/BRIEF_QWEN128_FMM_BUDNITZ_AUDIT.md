# Independent Pure-Mathematics Referee Cross-Examination: Real FMM Mod-4 Witt-Carry Census, Dyadic Records, and Chiral Non-Abelian Group-Ring Canons

You are an independent pure mathematician conducting a rigorous, adversarial, read-only referee review of two files in the current read-only directory:
- `REPORT.md` (325 lines)
- `verify_fmm_witt_budnitz.py` (1,108 lines)

CRITICAL READING RULE: Read files in slices of AT MOST 450 lines so nothing is truncated (`REPORT.md` 1-325; `verify_fmm_witt_budnitz.py` 1-400, 401-800, 801-1108). Verify EVERY line of code and EVERY proof step!

Start your response with a single-line verdict header:
`VERDICT: CONFIRMED_SOUND | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Audit ALL four mathematical axes rigorously:
1. **Real AlphaTensor `F_2` Matrix-Multiplication Mod-4 Witt-Carry Census (`20` schemes: `17` lift to $\mathbb{Z}$, `3` obstructed modulo `4`):**
   - Check the exact mathematical criterion for fixed-target / unrestricted $\mathbb{Z}/4\mathbb{Z}$ lifting of a binary rank-$R$ tensor decomposition $T = \sum_{i=1}^R u_i \otimes v_i \otimes w_i \equiv M \pmod 2$: is the linearized tangent-space equation $\mathrm{d}T(\delta u, \delta v, \delta w) \equiv \mathrm{carry}(T, M) \pmod 2$ truly BOTH necessary AND sufficient for unrestricted $\mathbb{Z}/4\mathbb{Z}$ lifting (including arbitrary shifts in all factor entries AND arbitrary target sign flips or fixed target)? Check carefully whether the report's scope ("unrestricted mod 4" vs "fixed-target mod 4" vs "mode-gauge") matches the exact linear system solved in `verify_fmm_witt_budnitz.py`!
   - Verify the dual detector soundness for `<4,4,4>` rank-47 (`272`), `<4,4,5>` rank-63 (`320`), and `<5,5,5>` rank-96 (`541`), and verify the exact `.npy` parser and integer signing check for the `17` liftable schemes!
2. **Classic Dyadic $\mathbb{Z}[1/2]$ Oblique Record Schemes (`ranks 702, 949, 1224`):**
   - Verify exact denominator-clearing, exact matrix-multiplication identity over $\mathbb{Z}$, and the 2-adic leading-sum valuation calculation (`4, 6, 1`).
3. **Audit of the 4 Modular/Binary Lifting Papers (Quadratic Walsh / Degree-2 Proper Lifting, One-Sided Mod-2 Canons, Binary Correlation, Modular Intersection Thresholds):**
   - Check whether the report's audit verdicts, independent resolution of the missing $A_4$ labeling & rank-five extension, cubic Patt rule / diameter-4 minimality, `76,944` binary correlation cases, and intersection thresholds (`2q-3, 3, 1`) are mathematically sound and faithfully implemented in `verify_fmm_witt_budnitz.py`.
4. **NEW Chiral Non-Abelian Group-Ring Canons Through Order 24 (`37` Non-Abelian Types) & Mod-4 / Odd-Prime Lifting Theorems:**
   - **Check completeness of the 37 non-abelian group isomorphism types up to order `24`!** (Specifically: are all non-abelian groups of orders `6 (1), 8 (2), 10 (1), 12 (3), 14 (1), 16 (9), 18 (3), 20 (3), 21 (1), 22 (1), 24 (12)` -> `1+2+1+3+1+9+3+3+1+1+12 = 37`? Wait — check order 16 (`14` total groups, `5` abelian -> `9` non-abelian) and order 24 (`15` total groups, `3` abelian -> `12` non-abelian)! Verify the group presentations and isomorphism distinctness in `verify_fmm_witt_budnitz.py`!)
   - Check the exact definition & proofs for:
     - First weak chiral binary pair at order `6`, first strong binary chiral motif at order `12` in $A_4$,
     - Exact counts on $A_4$ (`21,504` strong pairs lift freely mod 4; `1,728` fail sign lifting; `12,288` admit integer signs),
     - First free mod-4 obstruction among strong chiral pairs at order `24` in $A_4 \times C_2$,
     - The **Odd-Kernel Transport Theorem** (check EVERY hypothesis and proof step — is there any hidden assumption or edge case?),
     - Strong $\mathbb{F}_3$ chiral motifs beginning at order `6` (coefficients) / order `12` (subsets) AND the **All-Odd-Prime Dihedral Construction**!

Report every finding classified as `P0` (unsound theorem/proof or broken verification logic), `P1` (material scope/quantifier/group-classification/code gap), or `P2` (minor tightening/clarity), with exact line citations into `REPORT.md` and `verify_fmm_witt_budnitz.py`!
