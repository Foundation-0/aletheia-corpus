# SOP-27 Recursive Why-Peeling & T1–T4 False-Bedrock Sieve — `Foundation-0/math0` PR #274 (`davenport-cube-tiling-peak`)

**Portal:** `Foundation-0/math0` PR #274 (`studies/davenport-cube-tiling-peak`, commit `67e496d3`, author `@zero-aska`)
**Trigger Artifact:** `scratch/portals/math0_pr274/SUMMARY_PR274.md`
**Oracle Receipt:** `verify_pr274.py` (`checks=5186`, 3-mode R4 byte-identical `f57d7c29…30d41`) + Lean 4.36.0 `lake build` & `leanchecker --fresh` RC=0.

## 1. Layer-by-Layer Recursive Why-Peeling (SOP-25 × SOP-27)

- **Layer 0 (Surface Surprise):** At $n = m^{R+1}$, $\mu(n, R+1) = m^R$ via a cube tiling, yet stepping by $+1$ to $n = m^{R+1}+1$ drops strictly below $m^R$ (the "cliff"), AND independent verification of `FUTURE_BACK_UNLOCKS.md` Q6 revealed that in rank 2 ($R = 2, q = m^2$), the cliff persists across the **entire width-$m-1$ plateau** $n = m^3 + r$ ($1 \le r \le m-1$) and breaks **precisely at $r = m$** ($n = m^3 + m = m(m^2+1)$, confirmed for $m = 2, 3, 4, 5$).
- **Layer 1 — Why does $n = m^{R+1}+1$ cliff even though volume allows $q = m^R$?**
  - *Not* a Hajós geometry / volume obstruction (the volume bound is strictly slack at $n = m^{R+1}+1$).
  - It is a **counting / exponent-modulus obstruction**: any maximal $m^R$-witness at $n = m^{R+1}$ must be rigid (coordinate bijection / kernel $(-m, -m^2, \dots, -m^R, 1)$), so adding $+1$ breaks the exact carry-chain congruence $m^{R+1} \equiv 0 \pmod n$ without providing enough slack for a distinct modular factor.
- **Layer 2 — Why does the rank-2 cliff persist for ALL $1 \le r \le m-1$ and break PRECISELY at $r = m$?**
  - Look at the integer quotient $\lfloor n / m \rfloor$ for $n = m^3 + r$:
    $$\left\lfloor \frac{m^3 + r}{m} \right\rfloor = m^2 \quad (1 \le r \le m-1), \qquad \left\lfloor \frac{m^3 + m}{m} \right\rfloor = m^2 + 1.$$
  - Simultaneously, at $r = m$, $n = m(m^2 + 1)$ acquires the exact factorization $\mathbb{Z}/m(m^2+1)\mathbb{Z} \cong \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/(m^2+1)\mathbb{Z}$ (since $\gcd(m, m^2+1) = 1$), enabling a rank-1 lift from the $C_{m^2+1}$ kernel $(-m, 1)$ of capacity $m$ multiplied by the cyclic factor $m$ to reach capacity $m \cdot m = m^2$!
  - Conversely, for $1 \le r \le m-1$, $m \nmid n$ AND $\lfloor n/m \rfloor = m^2$, trapping the carry-chain rigidity across the full residue window $r \in \{1, \dots, m-1\}$.
- **Layer 3 — Why does the Lean proof replace hand Step 1 with `rigid`?**
  - Hand Step 1 used a window-count argument; Lean's `rigid` lemma directly enforces the coordinate-bijection rigidity on the extremal cube, superseding the window count cleanly. However, `rigid` hides *which* exact modular threshold ($r = m$) releases rigidity — leaving the cliff-radius generalization $n = m^{R+1} + r$ ($1 \le r \le m-1$ vs $r = m$) as the true higher-order invariant!

## 2. Four-Test False-Bedrock Sieve (T1–T4)

- **T1 (Prototype / Capacity / Bug Split):** PASSED. Both PR #274's `verify.py` (`2,681` checks) and our independent zero-shared-code `verify_pr274.py` (`5,186` checks, two distinct engines: exhaustive DFS + canonical cyclic-kernel enumeration) match 100% with 3-mode R4 parity and Lean `leanchecker --fresh` RC=0. Zero implementation bugs; hand Step 1 vs Lean `rigid` mismatch explicitly diagnosed and disclosed.
- **T2 (Basis / Metric / Representation Swap):** PASSED. Stripping cube-tiling geometry exposes that the cliff is purely an abelian-group carry/quotient obstruction ($\lfloor n/m \rfloor$ & $\gcd(n, m)$), NOT a Euclidean packing density wall.
- **T3 (Dual / Quotient / Inversion Flip):** PASSED. Inverting "when does the cliff stop?" reveals the quotient-step law $r = m \iff n = m(m^2+1) \cong C_m \times C_{m^2+1}$, predicting both the rank-2 break at $r = m$ ($m = 6$ kill test: $n = 216+r$ cliffed for $r = 1..5$, breaks at $r = 6$, i.e. $n = 222$) and the higher-rank prediction $n = m^{R+1} + r$ breaking at $r = m$ (or $r = m^{R-1}$? Falsifiable discriminant!).
- **T4 (True-Bedrock Certificate vs Open Boundary):**
  - **CERTIFIED BEDROCK** for PR #274's 8 Lean theorems (peak, below-peak, cliff at $r=1$, rank-2 left neighbour $m^3-1$, disjointness from `#251`).
  - **OPEN BOUNDARY (`PREREGISTERED_STRIKE`, not false bedrock):** The general cliff-radius theorem ($1 \le r \le m-1$ cliffed, break at $r = m$ in rank 2, and distinguishing $r = m$ vs $r = m^{R-1}$ in rank $R \ge 3$) is NOT yet proved for all $m$ — kill test at $m = 6$ ($n = 217..222$) and rank 3 ($m = 2$, $n = 17..20$) is the immediate falsifier.
