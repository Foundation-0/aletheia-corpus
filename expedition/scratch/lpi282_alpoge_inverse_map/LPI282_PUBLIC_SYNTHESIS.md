# Public Synthesis: Inverse-Unfolding Audit, Depth-5 Pinning, and Lean 4 Certificates

## 1. Convergent Verdict Across Three Independent Architectures

Independent unfolding audits and our depth-5 cross-check converge on `INVARIANT_OBSTRUCTION_SURVIVES_UNFOLDING` (`31,836` exact zero-float checks, zero failures, all three tracks bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error`).

Unfolding restores pointwise integrality via marked jets and opens an inadmissible carry-cut counting escape (`7825 > 6878`), while leaving every admissible collective Witt-jet, amplification, and four-point wire obstruction unchanged.

## 2. Exact Depth-5 Pinning and Mechanism Tests

- **Depth `m = 5` pinning kill gate (`W_6(F_7)`):** Exact shift-preserving univariate specialization across `L = 4..10` confirms `max_drop(m = 5, L) = floor(L / 4)` (`1, 1, 1, 1, 2, 2, 2`) with `top_dim(L = 8, drop >= 2) = 1` (`Q_3^2` alone). The `kappa = 4` (`1/4`) ceiling stays pinned at `m = 5` despite the newly verified universal `r >= 3` integer syzygy family `Q_r`.

- **Homogenization and power amplification (`Op1` T1, `Op3` T3):** Across primes `p <= 31`, `W_2`-invariant homogenization with the infinity pole bound matches affine cubic slack identically (`6p + 3 - 6p = 3`), with an exact `mod p^2` Witt carry discrepancy formula. Power amplification `P -> P^N` (`N in {2, 3}`) scales `(d, e, v_0, v_1)` linearly, leaving slope thresholds invariant.

- **Four-point wire metric (`Op5` T5):** Additive star-tree weights equalize all three pair sums (`625` tuples); bipartite ranks on `7` benchmark 4-leg tensors over `F_2, F_3, F_5` give zero additive violations; crossing-cut geometric means create a strict four-point violation yet fail direct-sum additivity by `(1 + X^b) - (X^a + X^{b - a}) = (X^a - 1)(X^{b - a} - 1) > 0`.

## 3. Standalone Lean 4 Certificates and Recursive Why-Peel

- **Repository commit:** `[REDACTED_SECRET:private_org_ref]@be4cfd386d5bee1052c689bd02fdfa2b951511b1` adds `lean/Definition/S6Parent/UnfoldingInvariance.lean` (`8` pure-`Init` theorems, `3/8 []` + `5/8 [propext]`, zero `sorry`, zero `Classical.choice`, `465/465` audited decls, `189/189` `S6Parent/` choice-free, `leanchecker --fresh RC=0`).

- **Companion Why-Peel:** `SOP27_WHY_PEEL_LPI282_UNFOLD.md` seals Layers L1 to L3 and the T1 to T4 false-bedrock sieve, separating certified algebraic bedrock from three open falsifiable boundaries (admissible `lvl(1) = 0` pole payment, explicit additive non-star-tree 4-leg functional over `Z`, and uniform `m`-free, `p`-free amplification).

- **Honest scope and air-gap:** `0/6` open target conjectures proved; private exact checks and consolidation notes remain strictly air-gapped under `0600` local storage.
