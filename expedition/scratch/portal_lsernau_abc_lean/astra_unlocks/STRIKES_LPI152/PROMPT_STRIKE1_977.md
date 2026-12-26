# STRIKE 1 (LPI-152): Formalize Erdős #977-Main & Eq. (G) Full-Mass Non-Wieferich Sum in Lean 4

## Context & Existing Files
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`
- Existing pilot to inspect first: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos977FromAbc.lean`
- Reference mathematical derivations (read relevant sections):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S3_DERIVED_SYZYGY_ASTRA.md` (§ on #977 order-class sorting `ord_p(2) | m`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S6_FIVE_PATH_CONVERGENCE_BRAID.md` (eq. (F) and eq. (G))

## Objective
1. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean` formalizing cleanly in Lean 4 (ZERO `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
   - **(F) Filtered Order-Class Product Lemma:** Bounding `log rad(V)` via order classes `ord_p(a) | m` -> `<= tau(m) * sqrt(Y * log Y * log a) = o(n)` (or the exact discrete/explicit finite-n bound needed to defeat the exponent-2 barrier!).
   - **Multiplicity / Square-Factor Lemma:** `(rad V)^2 | V * S_1(V)` separating simple primes `p || a^n ± 1` (all odd simple primes here are non-Wieferich to base `a`!).
   - **Erdős #977-Main:** `P^+(a^n ± 1) > n^(2 - η)` for all sufficiently large `n` (both conditional on an explicit exponent-2 `abc` hypothesis AND instantiated unconditionally via `abc-lean`'s compiled `abc` theorem if cleanly importable!).
   - **Eq. (G) Full-Mass Non-Wieferich Prime Sum:** `∑_{p || a^n ± 1, p > n^(2-η)} log p = n log a - o(n)` (under full `abc`, or explicit asymptotic form matching `S6`).
2. **CRITICAL LEAN SERIALIZATION (`K-06`):** Whenever invoking Lean, ALWAYS serialize using:
   `flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean`
   from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`. NEVER run `lake build` on the whole repo!
3. Check `#print axioms` on EVERY main theorem and record exact axioms + compilation receipt.
4. Also inspect if `Erdos977OrderClass.lean` directly closes or matches any open statement in `Foundation-0/math0`, `google-deepmind/formal-conjectures`, or `facebookresearch/atlas-lean` (read-only check if local clones exist in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE1_SUMMARY.md` (STRICTLY <= 30 lines: exact theorems compiled, `#print axioms`, conditional vs unconditional status, exact next PR target).
