# Recursive Why-Peel: Why Inverse Unfolding Preserves the Witt-Jet and Star-Tree Obstructions

## 1. The Convergent Surprise (Prediction vs Observation)

**Original expectation:** Inverting the forward cleanup map toward unfolded discovery spaces (homogeneous integral pairs, growing witness powers, relaxed carry budgets, marked jets, and moving-prime families) should widen the search fiber enough to break the collective Witt-jet, amplification, and four-point wire obstructions.

**Observed result:** Across three independent tracks (`31,836` exact zero-float checks, zero failures, three-mode R4 bit-identical) and `8` standalone Lean 4 theorems (`[REDACTED_SECRET:private_org_ref]@be4cfd386d5b`, `leanchecker --fresh RC=0`), unfolding restores pointwise integrality and opens a relaxed carry-cut counting escape (`7825 > 6878`, `13^m > 2 * 10^m`).

Yet every admissible obstruction survives intact (`INVARIANT_OBSTRUCTION_SURVIVES_UNFOLDING`). Unfolding expands ambient dimension and restores local marked jets, while leaving every global slope ratio, all-`k` collective syzygy, quarter-drop pinning ceiling (`m = 3, 4, 5`), and four-point wire wall unchanged.

---

## 2. Self-Directed Recursive Why-Peel (Layers L1 to L3)

### Layer 1: Why did unfolding the proof representation fail to break the walls?

Because the forward cleanup map compressed presentation choices inside fixed-level local spaces, whereas the obstructions are algebraic invariants of the underlying operators. Re-attaching homogeneous coordinates with the infinity pole bound preserves exact cubic slack (`6p + 3 - 6p = 3`), and raising witnesses to powers `P^N` scales all four jet invariants linearly.

Likewise, the universal syzygy family `Q_r` (`r >= 3`) is a polynomial identity over `Z`, invariant under every affine, moving-prime, or Adams reparameterization.

*Assumption peeled:* That the walls were compression artifacts caused by affine charts, `O(1)` cubic slack, or fixed witness powers.

### Layer 2: Why did carry-cut unfolding open exponential room yet fail admissibility?

Dropping the `W + L` carry cut lifts the counting barrier immediately (`7825 > 6878` at `m = 3`, `13^m > 2 * 10^m` for `m >= 3`). Yet Witt multiplication forces superadditivity on stable level weights: `lvl(j + 1) >= p * lvl(j) + p^j * lvl(1)`, forcing `j * p^j <= lvl(j)` whenever coordinate 1 pays its pole weight `p`.

The relaxed escape `lvlEsc(j) = (j - 1) * p^j` satisfies superadditivity only by setting `lvl(1) = 0`, defaulting on the low-coordinate pole condition.

*Assumption peeled:* That counting room obtained by relaxing a linear cut corresponds to an admissible Witt-ring auxiliary witness.

### Layer 3: Why did depth `m = 5` pinning and four-point tensor unfolding still jam?

At depth `m = 5` (`W_6(F_7)`), new higher-level syzygies (`Q_4`, `Q_5`, and the `Q_r` family) appear at `L = 5, 6`, yet their subleading `k = 2, 3` residues block deeper drops. Across `L = 4..10`, `max_drop(L) = floor(L / 4)` holds identically, with `Q_3` still the unique `1/4`-extremal generator at `L = 4` and `L = 8`.

On four-leg tensors, additive wire weights `theta_p + theta_q` equalize all three pair sums, and single bipartite cuts tie the two largest pair sums. Crossing-cut weighted geometric means obey `(1 + X^b) - (X^a + X^{b - a}) = (X^a - 1)(X^{b - a} - 1) > 0`, breaking direct-sum additivity strictly for every nontrivial weight.

*Assumption peeled:* That adding higher Witt strata (`m = 4, 5`) loosens the `1/4` ceiling, or that combining standard bipartite flattening ranks can manufacture an additive four-point violator.

---

## 3. Mandatory T1 to T4 False-Bedrock Sieve

### T1: Prototype, Capacity, and Bug Split

**PASS.** Three independent architectures executed `31,836` exact integer and rational checks (`17,523` + `11,077` + `3,236`, zero floats, zero bare asserts, three-mode R4 bit-identical), backed by `465/465` audited Lean 4 declarations (`189/189` in `S6Parent/` with zero `Classical.choice`, `leanchecker --fresh RC=0`).

A higher-prime control (`p = 7` vs `p = 5`) explicitly caught and removed a small-prime `k^5 = k` collision at `m = 4, L = 8`. The obstructions are neither bugs nor capacity limits.

### T2: Basis, Metric, and Representation Swap

**PASS.** Every major representation swap preserved the core invariants: affine charts vs homogeneous Witt pairs (exact carry discrepancy identity over `Z`, identical `O(1)` slack), direct witnesses vs `P^N` powers (`N in {2, 3}`), fixed `k` vs affine/moving-prime/Adams maps on `Q_r`, and depth `m = 3, 4, 5` pinning.

Two matched nulls (decorative `S_4` Lagrange invariance and unit-rescaling housekeeping) confirmed trivial singleton or overhang-only fibers: inverting noise yields zero gain.

### T3: Dual, Quotient, and Inversion Flip

**PASS.** Dualizing the obstructions produced positive structural theorems now machine-checked in `UnfoldingInvariance.lean` (`be4cfd386d5b`): the universal `r >= 3` integer syzygy family `Q_r`, the exact Witt homogenization carry formula, and the `Q_3` extremal `1/4`-attaining line persisting through `W_6(F_7)`.

It also yielded the exact algebraic superadditivity margin `(X^a - 1)(X^{b - a} - 1) > 0` characterizing what any genuine additive four-point tensor functional must avoid.

### T4: True Bedrock Certificate vs Open Boundaries

**Certified Algebraic Bedrock (HALT on these sub-routes):** Unconditional Pure-`Init` Lean 4 proofs (`be4cfd386d5b`) close (i) fixed-level commutative Witt-jet box cuts under power amplification, affine/Adams unfolding, and `lvl(1) >= p` stable weights, (ii) `O(1)` cubic slack under `W_2`-invariant homogenization with infinity bounds, and (iii) star-tree wire metrics plus bipartite geometric means.

**Tagged `FALSE_BEDROCK_SUSPECT` / Open Boundaries (not covered by T4):** Three crisp, falsifiable escapes remain open and halt further speculative peeling without metaphysical padding:

1. **Admissible `lvl(1) = 0` pole payment:** Construct a Witt-stable level weight escaping `j * p^j` that still pays low-coordinate pole conditions (would collapse one tower level).

2. **Genuine non-star-tree additive spectral point:** Exhibit one explicit multiplicative, direct-sum-additive, restriction-monotone functional over `Z` violating the four-point condition on four-leg tensors (would replace the diagonalization seed).

3. **Uniform `m`-free, `p`-free amplification carrier:** Construct a global self-amplifying family whose local constants do not degrade with depth `m` or prime `p` (remains outside fixed-size local invariants).

Honest scope: `0/6` open target conjectures proved.
