# Assignment: Exact Kuo / Desnanot-Jacobi Condensation, 4k-Cycle Kasteleyn Parity & the Non-Pfaffian K_{3,3} Obstruction
Working repo: `/tmp/work_lpi57_3_math0` (`Foundation-0/math0`).
Create branch `feat/kuo-condensation-nonpfaffian-k33` off `HEAD` and place all new files inside `studies/kuo-condensation-nonpfaffian-k33/` (do NOT modify root files or existing workflows).

## Scientific Core (Exact Algebraic Combinatorics & Non-Pfaffian Obstruction)
Build and formally verify a four-part exact bridge connecting graphical condensation, Kasteleyn orientation parity, and Little's $K_{3,3}$ non-Pfaffian boundary:
1. **Exact Desnanot-Jacobi / Dodgson Determinant Condensation & Pfaffian Plücker Identity (Universal over `Int`):**
   - Prove universally over `Int` the **3x3 / 4x4 Desnanot-Jacobi (Dodgson) condensation identity**: for any `3x3` (and `4x4`) integer matrix `A`, `det(A) * det(A_center) = det(A_NW) * det(A_SE) - det(A_NE) * det(A_SW)`.
   - Prove universally over `Int` the **exact `4x4` and `6x6` Skew-Symmetric Pfaffian-Determinant identity** (`det(S) = pf(S)^2` for `4x4` skew-symmetric `S`, AND the **exact `6x6` Pfaffian Plücker / Kuo 3-term identity** `pf(S) * pf(S_{1234}) = pf(S_{12}) * pf(S_{34}) - pf(S_{13}) * pf(S_{24}) + pf(S_{14}) * pf(S_{23})` for arbitrary skew-symmetric `6x6` integer matrices `S`!).
2. **Exact Kasteleyn `4k` vs `4k+2` Cycle Sign-Parity Dichotomy:**
   - Prove the exact parity law explaining why bipartite `2m`-cycles split at `m` even (`4k`) vs `m` odd (`4k+2`):
     - Under uniform `+1` biadjacency weights, `perm(C_{2m}) = 2`, while `det(C_{2m}) = 1 + (-1)^{m-1}` — hence `det(C_6) = 2 = perm(C_6)` (`4k+2` needs EVEN negative edges), whereas `det(C_4) = 0 != 2 = perm(C_4)` (`4k` needs ODD negative edges!).
   - Verify exact graphical Kuo condensation `M(G) * M(G - {a,b,c,d}) = M(G - {a,b}) * M(G - {c,d}) + M(G - {a,d}) * M(G - {b,c})` via exact integer matching enumeration + exact Kasteleyn determinant across Aztec diamonds `AD_1..AD_4` (`M(AD_n) = 2^{n(n+1)/2}`: `2, 8, 64, 1024`), even cycles `C_4, C_6, C_8, C_{10}, C_{12}`, and planar grids (`2x2, 2x4, 4x4`, `M(4x4) = 36`).
3. **Exact Non-Pfaffian $K_{3,3}$ Obstruction Theorem (All 512 Signings + Sharp Bound $|\det(S)| \le 4 < 6 = \operatorname{perm}(J_3)$):**
   - Prove formally over ALL `S in {-1, +1}^{3x3}` (both structurally via `S_{ij} in {-1,1} -> det(S) ≡ 0 (mod 4)` or exact sharp upper bound `|det(S)| <= 4`, AND verified across all `512` signings!) that **NO $\pm 1$ signing of $K_{3,3}$ realizes $\operatorname{perm}(J_3) = 6$**:
     - Exact distribution over all `512` signings of `J_3`: `det = 0` (`192`), `|det| = 2` (`0` — prove why `det(S)` is ALWAYS a multiple of `4` for EVERY `S in {-1,+1}^{3x3}`!! Wait: verify exact mod-4 theorem: changing any entry of `J_3` changes `det` by `±2 * (±2 or 0) = ±4 or 0`, and `det(J_3) = 0`, so `det(S) in {-4, 0, +4}` ALWAYS — `4 | det(S)` and `|det(S)| <= 4`! Verify the exact count of `0`, `+4`, `-4` among all `512` signings (`224` zero, `144` `+4`, `144` `-4` — check via exact oracle!)!).
     - Even stronger: prove why `4 | det(S)` AND `|det(S)| <= 4` for ALL `S in {-1, +1}^{3x3}` (`6` is `2 mod 4` AND exceeds `4`, giving a **double obstruction**: parity mod 4 AND Hadamard-type bound `|det| <= 4 < 6`!).
   - Also test a **Planar Perturbation Control**: removing ANY single edge from `K_{3,3}` (`K_{3,3} - e`, which is planar!) yields `perm = 4`, which IS realizable by an explicit Kasteleyn signing `det = 4 = perm` — proving `K_{3,3}` is a **sharp minimal non-Pfaffian obstruction**!
4. **Floating-Point Negative Control:**
   - Demonstrate an explicit ill-conditioned integer/rational near-singular condensation witness (`2^{54}` scaling) where `binary64` determinant/condensation loses the exact matching-count parity (`exact = 2` vs `binary64 = 0`), confined strictly to a volatile negative control.

## Mandatory 4-Language Independent Verification (ZERO Vacuity!)
1. **Pure-`Init` Lean 4.36.0 Proofs (`studies/kuo-condensation-nonpfaffian-k33/lean/`):**
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`).
   - Prove `>= 40` **genuinely universally quantified, non-tautological** theorems (ZERO hardcoded `9=9` tautologies!): universal `3x3` & `4x4` Desnanot-Jacobi identities over `Int`, universal `4x4` `det(S) = pf(S)^2`, universal `6x6` Pfaffian Plücker / Kuo 3-term identity over `Int` (`15` independent integer variables!), universal `4 | det(S)` and `-4 <= det(S) <= 4` for ALL `9` variables in `{-1, +1}` (proving `det(S) != 6` and `det(S) != -6` for EVERY signing of `K_{3,3}`!), exact `C_4` vs `C_6` Kasteleyn parity dichotomy, and exact `K_{3,3} - e` realizability witness (`det = 4 = perm`)!
   - Include `#print axioms <thm>` for EVERY theorem — every single one must report `[]` (no axioms).
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`studies/kuo-condensation-nonpfaffian-k33/python/verify_kuo_k33.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 80` forged certificates across `>= 8` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent C11 Strict Verifier (`studies/kuo-condensation-nonpfaffian-k33/src/kuo_k33_cert.c`):**
   - Independently recomputes ALL 512 `K_{3,3}` signings, `K_{3,3}-e` realizability, exact matching counts & Kasteleyn determinants for `C_4..C_{12}`, grids, Aztec diamonds `AD_1..AD_4`, Desnanot-Jacobi/Plücker identities, and all `>=80` mutant rejections directly from inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark checks/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & PR Ship:**
   - Include `check.sh` and concise technical `STUDY.md` (clean direct prose, ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/kuo-condensation-nonpfaffian-k33 --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/kuo-condensation-nonpfaffian-k33`, push to `origin` (`Foundation-0/math0`), open PR via `gh pr create`, and check `gh pr checks`.
   - Write a compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_LPI57_3_KUO_K33_MATH0_DEC13.md` and remove `/tmp/work_lpi57_3_math0` after verified push.
