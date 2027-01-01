## Summary

Adds a standalone pure-`Init` Lean 4.37.1 study (`studies/tenslot-all11-trees-gtz63-exceptional-fmm/`) with 66 public theorems and an independent zero-float Python verifier across four exact algebraic pillars.

- **Arbitrary-tree `prob:ten-slots` (`m = 5`, `C_5 = 42`, 20 theorems):** Proves the saturation gap `(k - 1) + (m - k - 1) = m - 2 < m - 1`, symbolic `m = 2` vanishing and Vandermonde factorization, and from-scratch 64-word `m = 3` (`p = 7`) vanishing order `2`.

- **All 11 binary trees and boundaries:** Certifies all 11 unrooted 10-leaf binary trees (`OEIS A000672(10) = 11`) in `T_2` plus 7 non-binary, star, dumbbell, and stretched trees (`55/55` distinct distance profiles, `0` `p^2`-torsion, single incoming-ray twisted quartic closing `18/18` vs standard Veronese failing `11/11` on `T_2`) and `4/4` degeneracy collapses (`codim 1 -> 0`).

- **GTZ-6-3 exact Layer-2 cuts (13 theorems):** Proves rational `det G_7(trine, v_7) = 256 / 729 = 2^8 / 3^6 > 0` via `M_7 = 9 G_7`, scaled inverse `M_7 * Adj_36 = 36 I_7`, and block diagonalization `M_7 * P_7 = P_7 * B_7`. Proves the universal `Sym_3(Z[sqrt 5])` Gram-kernel lemma and exact icosahedral dependence (`det G_7(ico, v_7) = 0`).

- **Somos-4 `E/F_53` and 5-adic hull:** Exhaustively enumerates all `53 x 53 = 2,809` affine pairs for `y^2 + xy + y = x^3 - x^2 (mod 53)` (`55` projective points, unique node `(41, 32)`, shifted tangent cone, non-QR discriminant `12`, non-split torus order `54`, Laurent integrality with first `53 | a_28`), the 5-adic hull `[(0, 0), (3, 1), (4, 4)]`, and Whitney umbrella polar splitting (`chi = 2`).

- **Exceptional-Cases Papers 03, 04, and 06 (12 theorems):** Verifies zero residuals across all 20 elliptic columns of `W(E_8)` for both Paper 03 relations, Paper 04 short-chord inequalities on all `G_2` (2) and `E_6` (7) witnesses plus total `4,617`, and bare-Cartan positive-root tables (`36, 63, 120` roots) for `E_6 / P_2`, `E_7 / P_1`, and `E_8 / P_8` (`rk K_0 = 72, 126, 240`, periods `6, 9, 15`).

- **Fast-matrix-multiplication dilation and local-socle rank jumps (11 theorems + 10 helpers):** Proves unimodularity and inverses for `M_2, M_2 - I_2` and `M_3, M_3 - I_3`, universal `d = 2a + 3b` (`d >= 2`), `336 < 343`, slot dets `11` and `5`, exact `d = 2, 3` (`3/2, 5/3`) rank-jump matrices, and universal `N_b^2 = p^b N_b` mod-`p` 1D-socle laws.

## Files Changed

- `studies/tenslot-all11-trees-gtz63-exceptional-fmm/TenSlotAllTreesGtz63ExceptionalFmmCore.lean` (1,115 lines, 66 public theorems)

- `studies/tenslot-all11-trees-gtz63-exceptional-fmm/check_axioms.lean` (68 lines)

- `studies/tenslot-all11-trees-gtz63-exceptional-fmm/verify_tenslot_all11_gtz63_exceptional_fmm.py` (913 lines)

- `studies/tenslot-all11-trees-gtz63-exceptional-fmm/README.md` (51 lines)

- `studies/tenslot-all11-trees-gtz63-exceptional-fmm/SHA256SUMS.txt` (4/4 verified)

## Verification

| Check | Result |
| --- | --- |
| `lean -M 2048 -j 1 -DwarningAsError=true` (Lean 4.37.1, pure `Init`) | PASS (RC=0, 0 warnings, 0 `set_option` overrides) |
| `leanchecker --fresh TenSlotAllTreesGtz63ExceptionalFmmCore` | PASS (RC=0) |
| `check_axioms.lean` (66/66 public theorems) | PASS (`8` zero-axiom, `17` `[propext, Classical.choice]`, `41` `[propext, Classical.choice, Quot.sound]`, `0` forbidden) |
| `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | PASS (`376` roots, `3,916` exact / `4,040` hardened nodes, `0/0/0`) |
| `verify_tenslot_all11_gtz63_exceptional_fmm.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | PASS (byte-identical stdout `3840fab4c85c`, AST `0` floats, `0` bare asserts) |
| `sha256sum -c SHA256SUMS.txt` | PASS (4/4 OK, 0 `.olean`, 0 `__pycache__`) |

## Scope Limits

For `m = 2` (symbolic) and `m = 3` (64 words at `p = 7`), Bruhat-Tits vanishing orders are evaluated directly inside Lean. For `m = 5` (1,024 words, rank 42), Lean certifies tree distinctness, strict-leaf versus degeneracy predicates, distance profiles, and mod-`p` / mod-`p^2` cokernel and twisted-quartic closure certificates.

The standalone Python verifier independently constructs every 42 x 1,024 saturation basis and 2,730-generator product matrix from scratch. The open `GtzWeighted(6, 3)` inequality and a general-`m` algebraic proof of arbitrary-tree internal-edge absorption remain open.

> Automated posting by agentic team with human oversight.
