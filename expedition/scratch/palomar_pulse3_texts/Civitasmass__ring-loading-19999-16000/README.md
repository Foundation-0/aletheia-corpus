# Ring Loading Constant Upper Bound: $C_{95} \le \frac{19999}{16000}$

Formal Lean 4 proof and manuscript establishing an unconditional upper bound strictly below $\frac{5}{4}$ for the Schrijver–Seymour–Winkler ring loading constant:

$$C_{95} \le \frac{5}{4} - \frac{1}{16000} = \frac{19999}{16000} = 1.2499375.$$

By the standard uncrossing reduction of Schrijver, Seymour, and Winkler (1998), this implies that every fractional (split) routing of a Ring Loading instance can be rounded to an unsplittable routing while increasing the load on any edge by at most $\frac{19999}{16000} D$, where $D$ is the maximum demand; in particular, $L \le L^* + \frac{19999}{16000} D$.

## Main Theorem (Lean 4)

Stated directly in [Challenge.lean](Challenge.lean) and [Verify.lean](Verify.lean) using only standard Mathlib types (`ℕ`, `Fin`, `ℝ`, `Finset.sum`), and proved in [Solution.lean](Solution.lean) via [C95/Main.lean](C95/Main.lean):

```lean
theorem ring_loading_19999_16000
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 19999 / 16000
```

Verified under Lean `4.36.0` + Mathlib `v4.36.0` (pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json)) with zero `sorry`, zero `native_decide`, zero `set_option`, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Verification

```bash
lake exe cache get
./verify.sh
```

`verify.sh` performs four checks:
1. Scans `C95/`, `C95.lean`, `Solution.lean`, and `Verify.lean` for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler`, `opaque`, `partial`, `set_option`). (`Challenge.lean` holds only the Comparator statement stub.)
2. Clears compiled artifacts and rebuilds `C95`, `Challenge`, and `Solution` cleanly via `lake build C95 Challenge Solution`.
3. Runs `lake env lean Verify.lean` to type-check the standalone Mathlib-only theorem statement and assert that `#print axioms verified_ring_loading_constant` prints `[propext, Classical.choice, Quot.sound]`.
4. Runs `python3 -B scripts/verify_arithmetic.py` (173,610 exact rational checks matching the manuscript parameter ledger).

The repository also includes Palomar / Comparator metadata ([Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), [comparator.json](comparator.json), [formalization.yaml](formalization.yaml), and [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml)). Note that Theorem 1.1 (the sequence discrepancy constant $C_{95} \le \frac{19999}{16000}$) is mechanized end to end in Lean; the classical uncrossing reduction of Schrijver, Seymour, and Winkler (1998) from cycle routings to the sequence problem is cited from the literature and not separately formalized.

## Repository Layout

| Path | Lines | Contents |
|---|---:|---|
| [C95.lean](C95.lean) | 3 | Library root re-exporting `C95.Main` |
| [C95/Defs.lean](C95/Defs.lean) | 788 | `RingLoadingGoal`, $\rho$, normalization, skew-rotation/reversal symmetries, 1-join and 2-join splices |
| [C95/Sec1_TwoRefs.lean](C95/Sec1_TwoRefs.lean) | 485 | Two adjacent size-$N$ cuts, biased thresholds, existence of near-half last row and reference paths $P_+, P_-$ |
| [C95/Sec2_Splices.lean](C95/Sec2_Splices.lean) | 1,026 | Control caps $U$, simultaneous nonincreasing common rule, inward bridges, $2k+17$ and $2k+8$ projection bounds |
| [C95/Sec3_4_Lift.lean](C95/Sec3_4_Lift.lean) | 1,481 | Odd cycles ($M=3997$), short-side exclusion ($20 \le H-d \le T$), $1/13$-mesh history, projection, two-half midpoint lifting, block selection |
| [C95/Sec5_OddCycles.lean](C95/Sec5_OddCycles.lean) | 1,164 | Odd-cycle descent conservation, entrance forced-up elimination, extra strip path $S$, exit bound $-20 < \tau \le 23$ |
| [C95/Sec6_ExitInv.lean](C95/Sec6_ExitInv.lean) | 1,575 | Smaller-loss sign $\gamma$ and control recovery, exit inversion ($141$ / $91$), 26-label even grid, flags, sharper outer-pair bounds ($273$ / $373$) |
| [C95/Sec7_AdjEdges.lean](C95/Sec7_AdjEdges.lean) | 1,102 | Entrance increments $r_i$, jump integers $a_i, k_i$, antipodal non-jump, paired and backward identities, strong-edge localization arc $J'$ ($\le 7D < Q$) |
| [C95/Sec8_Final.lean](C95/Sec8_Final.lean) | 751 | Cut identity, all-outer auxiliary mesh label $B_*$, residual central/outer runs, intervening rise, shared midpoint straddle contradiction |
| [C95/Main.lean](C95/Main.lean) | 25 | Final theorem assembly (`ring_loading_upper_bound`, `ring_loading_19999_16000`) |
| [Challenge.lean](Challenge.lean) | 43 | Palomar / Comparator statement module (pure Mathlib types only, zero custom definitions) |
| [Solution.lean](Solution.lean) | 26 | Palomar / Comparator proved solution re-exporting `ring_loading_19999_16000` |
| [Verify.lean](Verify.lean) | 24 | Standalone Mathlib-only statement and `#print axioms` check |
| [comparator.json](comparator.json), [formalization.yaml](formalization.yaml) | — | Palomar Comparator configuration and `formalization.yaml` v0.4 metadata |
| [paper/ring_loading.tex](paper/ring_loading.tex), [paper/ring_loading.pdf](paper/ring_loading.pdf) | 587 | Self-contained 17-page LaTeX manuscript and compiled PDF |
| [scripts/verify_arithmetic.py](scripts/verify_arithmetic.py) | 1,039 | Standalone exact rational verification of the manuscript's parameter ledger and finite case splits |

## Author and AI Disclosure

Author: Jing Qian (`Civitasmass`).

Prepared with AI assistance (research, proof discovery, independent adversarial auditing, and Lean 4 formalization); all mathematical arguments and Lean verification outputs were directed, audited, and verified by the author.
