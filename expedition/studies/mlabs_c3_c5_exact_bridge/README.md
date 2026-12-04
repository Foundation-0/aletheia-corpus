# Moissanite-Labs Convergence C3 + C5 Exact Bridge (`mlabs_c3_c5_exact_bridge`)

Self-contained CPU / Pure-`Init` Lean 4.36.0 / Exact-$\mathbb{Q}$ study unifying:

1. **Constructive Zero-Axiom Algebraic Core (`MLabsC3C5Bridge/ZeroAxiomRing.lean`, `185` public theorems, `0` axioms):**
   - Strictly `0`-axiom (`[]`) `Nat` arithmetic/order, Grothendieck integers `Z`, commutative Gaussian integers `GZ` (ring laws, conjugation homomorphism, Brahmagupta–Fibonacci norm `gzNormSq_mul`), and exact ordered rational field `Q` (`qAdd`/`qMul` ring & congruence laws, order compatibility, and constructive multiplicative inverse `qInv_exists_of_ne_zero`).
2. **Convergence C5 — Unified Finite-Mantissa Exactness Cliffs (`MLabsC3C5Bridge/C5MantissaCliffs.lean`, `47` public theorems, `0` axioms + `oracle.py`):**
   - **Lean-proved (`C5MantissaCliffs.lean`):**
     - Constructive `O(log a)` binary Euclidean division `divModFuel_spec`, single-binade (`v < 2^(p+1)`) `RneBinadeSpec`, universal evaluator correctness `rneBinadeEval_spec`, sharp binade exactness cliff `cliff_exact_iff`, prefix capacity `cliff_range_exact_iff`, and `+1`-ULP absorption & non-associativity witness `cliff_failure_witness` for all significand widths $p \ge 2$.
     - IEEE-754 `binary64` ($p = 53$) $W_{\max} = 64$ exact vs. $W_{\max} = 65$ `1`-ULP drop within the `128 * 65` group budget (`siliquant#77` / S47).
     - `BF16` ($p = 8$) `scale-256` absorption & non-associativity `(256 + 1) + 1 -> 256 != 258` (`siliquant` S72b).
     - Genuine IEEE-754 ULP-grid RNE `subUnityRneCarry_spec` & multiplicative `subUnityMulRne_unity_spec` driving recursive `bf16CarryIter`: proves tie-to-even `509 -> 508`, non-constant decay at `g = 510/512` (`512 -> 510 -> 508`), universal freeze at $g = (2^{f+2}-1)/2^{f+2}$, exact $> 170\%$ error at $t = 512$, and that $g = 511/512$ itself is exactly representable in `FP32` ($f = 23$, `511 * 2^15 <= 2^24`; multi-step products exceed 24 bits since `511^3 > 2^24`) (`warp-drive` `LLLM-SQ-01`).
     - Symmetric `INT8` `[-127, 127]` MXU capacity cliff (`EBG32:b136s8` sphere + Cauchy–Schwarz `Block-H2` `78 <= 127` vs. `WHT_8` `156 > 127`) and universal signed-`Z` 4-row `Block-H4` VNNI bound `|H_4 x|_∞ <= 28 <= 127` (`silikernels`).
     - Folded `bit1 ^ bit2 ^ bit3` upper-bit parity closure `block16_folded_parity_detects_all_48` (`48/48` on every epoch), `U_64` dyadic scale-shift `4 * 16 = 64 = 8^2`, non-square obstructions ($k^2 \neq 2, k^2 \neq 8$), and index-2 `D_16` parity cliff `bw16_d16_index2_parity_cliff` (`holoemit`, `silisense`, `wc-opti`, `p387`).
   - **Oracle-verified (`oracle.py`, exact `int`/`Fraction`):**
     - Exhaustive `[16, 11, 4]` Extended Hamming SECDED over all `2048` codewords (`2048/2048` clean, `32768/32768` SEC, `245760/245760` DED), LSB upper-bit blindness (`0/48`) vs. folded parity (`48/48`), and 4-epoch bit-plane partition (`plane = ep mod 4`: `{0, 16, 16, 16}`, union `48/48`).
     - Explicit `Block-H2`, `WHT_8`, and `H_4` matrix-vector peak derivation (`78`, `156`, `28`), `512`-step BF16 carry simulation, full `64 × 64` `U_64 U_64^T = I_64` check (`max_err = 0`), and `BW_16^int` `Q_16` membership/split (`1/2` vs. `1/1`).
3. **Convergence C3 — Unified Schur / Farkas / Krein / Anti-Goodhart Obstruction Game (`MLabsC3C5Bridge/C3ObstructionGame.lean`, `48` public theorems, `0` axioms + `oracle.py`):**
   - **Lean-proved (`C3ObstructionGame.lean`):**
     - Exact cleared-denominator Schur congruence `schur2_congruence_exact`, PSD equivalence `schur2_psd_iff`, negative-pivot refutation `schur2_not_psd_of_neg_pivot`, constructive rejection witness `(d, -b)`, and singular pivot range-inclusion `schur2_singular_range_inclusion_iff` + universal failure witness `(2b, -(a+1))` giving $-4 b^2 < 0$.
     - Universal $2 \times 2$ Hermitian $\mathbb{Z}[i]$ Schur congruence `herm2_schur_congruence_exact`, PSD sufficiency `herm2_psd_of_det_nonneg`, and concrete $3 \times 3$ Hermitian $\mathbb{Z}[i]$ witness `hermitian_3x3_schur_psd_witness` (`det(S) = 76`).
     - General $m \times n$ exact-$\mathbb{Z}$ Farkas infeasibility certificate soundness (`farkas_infeasibility_exact`), LP weak duality (`farkas_lp_weak_duality`), `mcproof` dual floor `13`, and `continuum` Wall-Breaker `3^53 - 2^84 = 40432553845953101497907`.
     - Sesquilinear `kreinInner` scaling & eigen-pairing zero (`kreinInner_eigen_pairing_zero`, `krein_eigen_pairing_zero_exact`), broken-PT null norm (`krein_broken_pt_null_norm_exact`), `BRIDGE_12` non-scalar `G_3 = diag(3, 1, 1)` order split (`n_-(UL) = 1 != 2 = n_-(LU)` vs. scalar `I_3` blindness), and formal pullback congruence obstruction `krein_neg_subspace_blocks_psd_congruence`.
     - Master tri-certificate theorem `c3_obstruction_game_master` (with non-vacuous $m=2, n=1$ Farkas instantiation & congruence pullback), conservative `loom` anti-Goodhart bound `k_h = 70`, `transverse-interp` `GL(2)` bilinear readout invariance, `warp-drive` singular `G_B` range inclusion, `siliquant` `R_cross` reversal identity, and genuine operational-semantics `HoloIR` obstructions (`holoemit_single_insn_cannot_add32`, `holoemit_bitwise_prog_cannot_add32`, `holoemit_warp_shuffle_unreachable`, `holoemit_ir_arithmetic_gap_obstruction`) over `holoemit`'s actual 12-op `HoloInsn` IR.
   - **Oracle-verified (`oracle.py`, exact `int`/`Fraction`):**
     - `80`-triple 2×2 Schur sweep (`31/34/15`), `3 × 3` Hermitian `Z[i]` Schur + `6 × 6` real symmetric lift (`det = 76`, inertia `[6,0,0]`), `warp-drive` stacked Gram (`N=4`, `N=8`, non-trivial `G_B != G_A` inertia `[8,0,0]`, non-zero singular `G_B` inertia `[1,1,0]`), Farkas ray (`b^T y = -32/113`), Krein `BRIDGE_12`, sharp rational anti-Goodhart threshold (`k_h = 66` PASS vs. `k_h = 65` FAIL; `k_h = 70` PASS), exact `G5-07` cross-polytope RREF/nullspace rank audit (`diag(3,2)`: `0 != 1`; `3I`: `1 != 2`; `n=3 diag(3,2,2)`: `1 == 1`), and positive/negative `G5-10` valuation bounds.
4. **Section 3.1 / 3.3 Cross-Repo Parity Audit & `holoemit` PTX-Bridge Dossier:**
   - Full source-line verified report at `../../verification/reports/MLABS_C3_C5_PARITY_REPORT.md` (separating confirmed bugs/gaps from false alarms against live disk checkouts).

## Layout

| Path | Role |
|---|---|
| `lean/MLabsC3C5Bridge/ZeroAxiomRing.lean` | Strictly `0`-axiom constructive `Nat`, Grothendieck `Z`, Gaussian `GZ` ring, and rational `Q` ordered-field core (`185` theorems) |
| `lean/MLabsC3C5Bridge/C5MantissaCliffs.lean` | Unified C5 finite-mantissa cliff, genuine RNE carry-scan, & signed `H_4` theorems (`47` theorems, `0` axioms) |
| `lean/MLabsC3C5Bridge/C3ObstructionGame.lean` | Unified C3 Schur/Hermitian/Farkas/Krein & operational `HoloIR` obstruction theorems (`48` theorems, `0` axioms) |
| `lean/VerifyAxioms.lean` | Exhaustive `#print axioms` verification over all `280/280` public theorems |
| `oracle.py` | Zero-shared-code exact-$\mathbb{Q}$ oracle (`int`, `Fraction`, `math.gcd`, `math.isqrt`, `0` floats, `0` bare `assert`s, atomic `O_NOFOLLOW` I/O) |
| `test_oracle.py` | Unit, boundary, Lean lexer/tamper, and `16/16` R5 falsification control suite (`100.0%` mutation kill target) |
| `STAGE1_VERDICT.json` | Canonical signed verdict emitted by `oracle.py --live-lean --emit --check` |
| `STAGE1_REPORT.md` | Deterministically rendered Stage-1 report bound to `STAGE1_VERDICT.json` |
| `SHA256SUMS` | SHA-256 manifest of all study artifacts |

## Reproduction (CPU-Only, `CUDA_VISIBLE_DEVICES=""`)

```bash
# 1. Exact 3-mode R4 bit-identical replay (test suite + embedded 16/16 R5 controls + static oracle)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" python3 $flags test_oracle.py
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py --test | sha256sum
  CUDA_VISIBLE_DEVICES="" python3 $flags oracle.py | sha256sum
done

# 2. Live isolated Lean 4.36.0 build + -DwarningAsError + 280/280 exact-name 0-axiom check + leanchecker --fresh + disk parity
CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --check > /dev/null

# 3. Mutation testing (100.0% kill rate) & Aletheia audit-check (0 findings, R4 scripts included)
PYTHONPATH=../../publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate \
  oracle.py --test-cmd "python3 -I -B test_oracle.py" --work-root . --max-mutants 0 --guards require_ok
PYTHONPATH=../../publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check \
  . --lean-audit --allow-project-import MLabsC3C5Bridge --scripts oracle.py test_oracle.py --safety-scan --include-host-hygiene
```
