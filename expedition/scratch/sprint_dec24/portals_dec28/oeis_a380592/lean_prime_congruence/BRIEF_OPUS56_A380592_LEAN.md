# Pure-Math Formalization Strike (`Init`-Only Lean 4.37.1): OEIS A380592 Prime Congruence & Orbit Reduction

## Objective
Formally prove, unconditionally in **`Init`-only Lean 4.37.1** (ZERO Mathlib, ZERO Batteries, ZERO external packages, ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`/`native_decide`), the newly discovered **Prime Congruence Theorem for OEIS `A380592`** (double round-robin tournaments on `n` labelled teams under 3/1/0 scoring with equal final scores across all `n` teams):

> For every prime $p$ and every positive integer $k \ge 1$,
> $$a(pk) \equiv \begin{cases} 0 \pmod p & \text{if } p \mid ((-2)^k - 1), \\ a(k) \pmod p & \text{otherwise.} \end{cases}$$

**IMPORTANT MATHEMATICAL INTEGRITY DIRECTIVE:**
- First read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/deliverable/RESULTS.md`, `BOUND.md`, and `deliverable/src/` (read-only! Do NOT modify `oeis_a380592/deliverable/`!).
- Adversarially test EVERY edge case FIRST — especially $p = 2$, $p = 3$, $k = 1$, and $p \mid (2^k - (-1)^k)$ — against exact small values `a(1)..a(12)`!
- If the theorem holds for ALL primes $p$ and ALL $k \ge 1$ unconditionally, prove the exact unconditional statement directly from the combinatorial definition of equal-score double round-robin tables (e.g., via the $\mathbb{Z}/p\mathbb{Z}$ cyclic shift action on $k$ blocks of $p$ teams, orbit-stabilizer modulo $p$, and exact evaluation of the fixed-table score condition / $p$-team cyclic-block sum!).
- If ANY edge case (e.g. $p = 2$ or $p = 3$) requires a sharpened condition or counterexample, PROVE the exact sharpened theorem (and formally verify the counterexample to the over-broad statement)! Never smuggle a vacuous or weakened definition.

## Workspace & Deliverables
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/`
- Deliverable package directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/deliverable/`
  - `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml`, `lake-manifest.json` (`packages = []` — 100% `Init`-only!)
  - Root module `A380592Congruence.lean` + clean submodules `A380592Congruence/*.lean`
  - `AxiomAudit.lean` (`#print axioms` on EVERY main theorem confirming ONLY `[]`, `[propext]`, or `[propext, Quot.sound]`, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `ofReduceBool`)
  - Also formalize (if clean and fast):
    1. Exact definition of double round-robin match assignments (ordered pairs `(i, j)` with `i ≠ j`, outcome in `{win, draw, loss}` giving `(3,0), (1,1), (0,3)` points), total points conservation ($\sum_i s_i \in [2n(n-1), 3n(n-1)]$, equal-score target range), and `a(n)` as the exact cardinality (counting function over finite assignments).
    2. Exact cyclic $\mathbb{Z}/p\mathbb{Z}$ block-shift action on `Fin k × Fin p` (or `Fin (p * k)`), orbit-size divisibility (`p ∣ card(non-fixed)` for prime `p`), reducing `a(p * k) ≡ card(fixed equal-score tables) (mod p)`.
    3. Exact collapse of fixed tables to block-quotient tables + diagonal $p$-cyclic blocks: proving the exact fixed-table count equals $c_{p,k} \cdot a(k)$ (or exact congruence modulo $p$) and evaluating the factor modulo $p$ via the exact polynomial/generating-function or combinatorial identity yielding `(-2)^k - 1` (and proving the exact small ground-truth checks `a(1)=1, a(2)=3, a(3)=57` directly from the same `a(n)` definition so non-vacuity is kernel-certified!).
    4. Bonus if time permits: formalize the exact `Blocks.lean` balanced-block lower-bound lemma and/or no-draw symmetry theorem inside the same `Init`-only package.
  - `README.md` (plain, clear prose passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`, ZERO internal IDs, ZERO host paths, ZERO em dashes).
  - `SHA256SUMS` covering every file in `deliverable/` (excluding `.lake/` and `SHA256SUMS` itself).

## Build & Verification Protocol (MUST USE LEAN ADMISSION POOL!)
- Wrap every `lake build` and `leanchecker` call with `host_resource_guard.py`:
  ```bash
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --pool lean --pool-wait 1200 --min-mem-gib 4 --timeout-seconds 600 -- \
    bash -lc 'cd ... && lake build --wfail && "$HOME/.local/bin/leanchecker" --fresh A380592Congruence && "$HOME/.local/bin/leanchecker" --fresh AxiomAudit'
  ```
- Verify `lake env lean AxiomAudit.lean` shows ONLY `[]`, `[propext]`, `[propext, Quot.sound]`.
- Remove `.lake/` from `deliverable/` ONLY after copying or verify `SHA256SUMS` excludes `.lake/` cleanly (best: build in `work/pkg/`, copy clean sources into `deliverable/`, build & `leanchecker --fresh` in an isolated copy under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_selfcheck/`, then delete that snap!).
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> `0` failures, `0` warnings.

## Final Report (`<= 45` lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/OPUS56_A380592_LEAN_REPORT.md` with:
- Exact theorem statements proved (including exact handling of `p = 2, 3` and any sharpened edge cases discovered!)
- Module list, declaration count, build time, `leanchecker --fresh` RC, exact `#print axioms` output
- Ground-truth non-vacuity checks (`a(1), a(2), a(3)`)
- `apros` gate result & `SHA256SUMS` count.
