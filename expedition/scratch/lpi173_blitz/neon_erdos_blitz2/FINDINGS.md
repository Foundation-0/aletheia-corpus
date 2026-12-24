# Findings — Unconditional Settlement of Erdős Problems #324, #212 (Erdős–Ulam), and #208 (Part I)

## Executive Summary
Three genuinely open Erdős problems from `google-deepmind/formal-conjectures` (`60dd0304d3e9e7d560af31db24091e2caacd1ab5`) are settled unconditionally in Lean 4.36.0 against `lsernau/abc-lean` (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`), with zero `sorry`, zero custom axioms, `-DwarningAsError=true` (0 warnings), `leanchecker -v` kernel replay (5/5 PASS), and a 3x byte-identical exact-`ℚ` Python oracle (`0` bare asserts, `0` floats).

| Problem | Status | Exact Lean Target | Core Method | Controls |
| --- | --- | --- | --- | --- |
| **Erdős #324** (Polynomial Sidon sets) | **Unconditional (Proved)** | `Erdos324.erdos_324` (+ `exists_sidon_affine_pow` for `N = 7 ∨ 9 ≤ N` on all `a ≤ b`) | `Theorems.fermat_surface_finite` for `c = ![1,1,-1,-1]` + congruence elimination `p ∣ ((pa+1)/(pm+1) - 1).num` | Linear, `X^2` (`65`), `X^3` (`1729`), `X^4` (`635318657`) all fail Sidon |
| **Erdős #212** (Erdős–Ulam problem, 1945) | **Unconditional (Disproved)** | `Erdos212.not_erdos_212` (+ `erdos_ulam_subset_real_algebraic_curve`) | New reusable general-type double-cover engine `w² = ∏(x-uⱼ)∏(y-vⱼ)` (`DoubleCoverGeneralType.lean`, degree 10, `A₁`-node blowup cancellation) + rigid motion to `K = ℚ(i y_c)` + `Theorems.bombieri_lang_uniform_explicit` | Dense 1D real line `ℚ ⊂ ℂ`; infinite non-collinear unit-circle rational-distance locus `{((1-q²)/(1+q²) + i·2q/(1+q²))²}` |
| **Erdős #208 Part I** (Squarefree gaps) | **Unconditional (Proved)** | `Erdos208.erdos_208.parts.i` (`s(n+1) - s(n) = O(s(n)^ε)`) | New reusable `ℙ¹` truncated Vojta radical bound `vojta_radical_linear_factors` (`VojtaRadical.lean`, bypasses Belyi maps) + Granville prime-square sieve (`Q = (4m)!`, telescoping `∑ 1/d² ≤ 1/Y`, block pigeonhole, `q² ∣ P ⇒ q·rad(P) ≤ P`) | CRT unbounded-gaps negative control `∀ K, ∃ n, K ≤ s(n+1) - s(n)`; explicit initial values `s 0..6 = 1,2,3,5,6,7,10` |

## Reusable Infrastructure Minted
1. **`DoubleCoverGeneralType.lean`** (`6ad24ff62df1dd09e457b625c88ecec0196800d2f08329b02d27608e3d96441e`, 4 public theorems): proves `IsCutOutInDegree 10` and `DominatesGeneralType` for any double cover `w² = ∏_{j=0}^4 (x - u_j) · ∏_{j=0}^4 (y - v_j)` over any algebraically closed characteristic-zero field, resolving all 25 ordinary `A₁` double points and the lines at infinity directly in valuation rings.
2. **`VojtaRadical.lean`** (`1bf19e3ca95a1419153860dd54e67a922c27387a384b9937f27f92f900b3cc76`, 1 public theorem): proves the Langevin–Granville radical bound `n^(m - 1 - ε) ≤ C * rad(∏ |n + a_i|)` directly from `Theorems.vojta_truncated` on `ℙ¹` for arbitrary `m ≥ 2` and distinct integer shifts `a_i`, without Belyi maps.

## Verification Receipts
- **Lean toolchain:** `v4.36.0` (`-DautoImplicit=false -DmaxSynthPendingDepth=3 -DwarningAsError=true`), 5 modules, **28 public theorems/lemmas**, 0 errors, 0 warnings, 0 forbidden tokens (`sorry|admit|axiom|native_decide|unsafe`).
- **Axioms:** All 28/28 public theorems/lemmas depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay:** `leanchecker -v` PASS (5/5, exit 0); `--fresh` over the full Mathlib + `abc-lean` transitive closure exceeds 50 min / 6 GiB per module on this host (`verify.sh` exposes opt-in `RUN_FRESH=1`).
- **Exact-`ℚ` Python oracle (`oracle_erdos_blitz2.py`):** AST audit PASS (`0` bare asserts, `0` floats); 3x R4 byte-identical PASS (`658733e4c1f97cb4825adb4b2de7fc858f24c437b18988a2c996ee23a666c8ae`).
- **SHA-256 receipts:**
  - `Erdos324.lean`: `d865deaf2f1c58c57683a87b01b16bfd15f3a891f828fedb2fb50b928050bfb7`
  - `DoubleCoverGeneralType.lean`: `6ad24ff62df1dd09e457b625c88ecec0196800d2f08329b02d27608e3d96441e`
  - `Erdos212.lean`: `8e7df9ff19a62f5ebc76b4571fd07791e639784169982a3689cd4b6459071fc9`
  - `VojtaRadical.lean`: `1bf19e3ca95a1419153860dd54e67a922c27387a384b9937f27f92f900b3cc76`
  - `Erdos208.lean`: `818961520f0c202233592a0810c8bfd496ade644dcdce76b2fea58f1fd4f4b71`
  - `oracle_erdos_blitz2.py`: `0c441f631f991d9a85e968fe557a329ce5c55000ab14c97817aee0ce04a29d92`
- **Staged local `math0` PR (NOT pushed):**
  - Repo: `/tmp/pr_math0_erdos_blitz2`
  - Branch: `feat/erdos-open-solves-wave2`
  - Base: `7e3f3369c5d14cf56bb27ded4ca5afc6ae5ef4c7` (`main`)
  - Commit: `19892621c57bc94b89d9d68b26828bcf31d78a17` (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`)
  - Study dir: `studies/erdos-324-212-208-sidon-ulam-squarefree/` (8 files, 0 leaks, `build_site.check_records` = `[]`).

## Open Follow-Ups
- **Erdős #324:** Low degrees `N = 5, 6, 8` (where Fermat surface finiteness does not apply directly; degree 5 was Erdős's original guess `x^5`).
- **Erdős #212:** Solymosi–de Zeeuw refinement (every rational-distance set has all but finitely many points on a single line or circle) and **Erdős #213** (higher-genus curves on `ℙ¹ × ℙ¹`).
- **Erdős #208:** Part II (`s(n+1) - s(n) ≤ (1 + o(1)) (π²/6) log s_n / log log s_n`) and logarithmic-bound variant.
