# Codex Cloud Frontier Strike #13: Weight-6 Hardware-Goldilocks (`kd^2/n > 13.5..25`) & Weight-8 (`kd^2/n > 33..45`) Exact CSS qLDPC World Records

## CRITICAL OUTPUT SIZE RULE (READ FIRST!)
Do ALL your C++ / Python / SAT / group-algebra search and EXACT minimum-distance certification inside the Cloud sandbox.
In your FINAL assistant message, output **ONLY** a compact, self-contained Markdown block of **AT MOST 6 KB** (no long prose, no full matrices if compact algebraic generators suffice) containing:
1. Exact live-table comparison against `https://qecchallenge.com` / `unitaryfoundation/qldpc-challenge` (fetched in Cloud sandbox).
2. For EVERY verified record code: exact `[n, k, d_X, d_Z, w_X, w_Z, kd^2/n]`, exact algebraic generator specification (group presentation + exact generator polynomial support tuples + exact shortening column indices, OR compact sparse row-index lists if `<= 4 KB`), plus the exact C++ / exact-MIP / meet-in-the-middle certification summary so our local machine can deterministically reconstruct `H_X`, `H_Z`, re-certify exact distance, and generate `Init`-only Lean 4.37.1 proofs in 60 seconds.

## Mission
We already hold 44 exact CSS qLDPC records beating the live `qecchallenge.com` board, led by `[[230, 62, 11]]` (`w=8`, `kd^2/n = 3751/115 = 32.6174`, with 7 codes above `kd^2/n > 32`) and `[[186, 12, 13]]` (`w=6`), `[[164, 10, 13]]` (`w=6`), `[[115, 10, 9]]` (`w=6`).

**Push into TWO brand-new world-historic frontiers NOT yet beaten:**
1. **Weight-6 Hardware-Goldilocks Gross-Breaker (`w <= 6`, target `kd^2/n > 13.5` to `25+`!):**
   - IBM's celebrated Gross code is `[[144, 12, 12]]` (`w=6`, `kd^2/n = 12`), Two-Gross is `[[288, 12, 18]]` (`w=6`, `kd^2/n = 13.5`).
   - Search non-Abelian 2-block group algebra (2BGA) codes (dihedral $D_m$, semidihedral, metacyclic, $A_4 \times C_m$, $S_4 \times C_m$, $SL(2,3) \times C_m$, generalized bicycle / twisted cyclic / lifted product codes) AND **weight-dropping commutation-preserving shortening** (deleting columns of `w=7, 8` high-`kd^2/n` parents that simultaneously drop every stabilizer row weight to `<= 6` while preserving `H_X H_Z^T = 0` and high `k, d`)!
   - Also check `w <= 6` pareto slots `n <= 400` on the live `qecchallenge.com` board (`d >= 8..20`).
2. **Weight-7 & Weight-8 Ultra-High-Rate Frontier (`kd^2/n > 33..45+` or `d >= 13..18`):**
   - Push beyond `[[230, 62, 11]]` (`32.62`) using non-Abelian 2BGA / bivariate bicycle / coupled cyclic + commutation-preserving shortening for `n <= 400` (`w <= 8`).

## Exactness Discipline
- NEVER claim heuristic/BP-OSD/Monte-Carlo distance as exact! EVERY claimed distance `d = min(d_X, d_Z)` MUST be **EXACTLY CERTIFIED** (exhaustive low-weight codeword search / meet-in-the-middle / exact integer linear program / exact branch-and-bound over ALL logical cosets in BOTH X and Z sectors, verified with zero heuristic gaps!).
- Check strict Pareto dominance against BOTH the live `qecchallenge.com` board AND direct sums of board codes.
- Keep final message **<= 6 KB** with exact reproducible generators!
