# Surgical 5-Item README Precision Fix & Re-Seal — `QldpcHolonomy`

The independent 7-gate blinded audit (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/BLINDED_AUDIT_QLDPC_HOLONOMY.md`) verified that **100% of the Lean proofs, cold build, `AxiomAudit.lean`, fresh `leanchecker`, and all 50 independent symplectic Pauli circuit runs passed with zero discrepancies**, and flagged exactly **5 precision omissions in `deliverable/README.md` ONLY**.

## Non-Negotiable Rules
- Touch **ONLY** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/README.md` and regenerate `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/SHA256SUMS` (verify that all other 28 files in `SHA256SUMS` retain their EXACT byte-identical SHA-256 digests!).
- Do NOT edit ANY `.lean`, `.py`, `.toml`, or `.json` file!
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before editing `README.md`, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> MUST pass `0 failure(s), 0 warning(s)`.
- ZERO git pushes, ZERO PRs, ZERO GPU usage.

## Exact 5 Fixes to Apply to `deliverable/README.md`
Read `BLINDED_AUDIT_QLDPC_HOLONOMY.md` and `deliverable/README.md` (and check the exact Lean signatures in `QldpcHolonomy/Depth.lean`, `TwinCover.lean`, `Local.lean`, `Summary.lean` to match 100% verbatim!), then fix all 5 items cleanly:
1. **Lines ~59–61 (`cross_linked_obstruction`, `pullback_gap`, `odd_order_gap`):** Explicitly include the positivity hypotheses `D > 0` in `cross_linked_obstruction` and `w > 0` in both `pullback_gap` and `odd_order_gap` (matching the Lean signatures exactly!).
2. **Line ~66 (`twin_two_iff`):** Explicitly include the `Separated a b` hypothesis in the stated equivalence for `twin_two_iff` (matching `QldpcHolonomy/TwinCover.lean` verbatim!).
3. **Line ~77 (`not_strong_of_parallel` / crosstalk obstruction):** Explicitly state that the crosstalk obstruction concerns **pulled-back** schedules and parallel base edges carrying **different voltages** (matching `QldpcHolonomy/Local.lean` verbatim!).
4. **Line ~97 (Li et al. depth-7 theorem):** Explicitly state the **distinct-products** hypothesis of Li et al.'s unrestricted depth-7 theorem (so it does not overstate Li et al.'s result for colliding products where depth-6 circuits exist), while clearly stating that our Lean theorem `bravyi_optimal` applies to label schedules of the `1×1` two-block construction.
5. **Line ~101 (prior-art credit on universal label-depth formula):** Explicitly credit that the exact universal label-depth formula `m + n + (m*n mod 2)` also follows by combining Nguyen et al.'s upper bound with Li et al.'s odd-product label obstruction, and describe our Lean theorem (`universal_depth`) honestly as certifying both directions in one `Init`-only Lean framework (and note clearly in the definitions/model section that the circuit interpretation of `Commutes` requires `Proper`, while `Schedulable` and `LiftSchedulable` enforce both collision-freedom and parity).

## Final Checks
1. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> confirm `0 failure(s), 0 warning(s)`.
2. Run a leak scan across ALL 29 tracked files in `deliverable/` (excluding `.lake/`) -> confirm `0 hits`.
3. Regenerate `deliverable/SHA256SUMS` (sorted `LC_ALL=C`, excluding `.lake/**` and `SHA256SUMS`), run `(cd deliverable && sha256sum -c SHA256SUMS)` -> confirm `29/29 OK`, `0` strays, AND explicitly verify by diffing old vs new `SHA256SUMS` that ONLY `README.md` changed digest (all 28 other files byte-identical!).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/FIX_QLDPC_README_RECEIPT.md` (`<= 20 lines`) summarizing all 5 fixes, `apros 0/0`, `0` leaks, old vs new `README.md` SHA-256, confirmation that 28/28 other files are byte-identical, and new `SHA256SUMS` SHA-256.
