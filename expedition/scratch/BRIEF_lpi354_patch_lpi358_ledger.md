# Fast Housekeeping: LPI-358 Ledger Registration + `lossless_coverage_gate.py` `axiom|opaque` Fix + `UPSTREAM_1337` Link Update & CI Check

Do NOT touch `unlocks_1337_dec25/`, `phi_keystone/`, or `scale_reversal_duality/` (active workers own those).

1. **Add `axiom|opaque` to `lossless_coverage_gate.py` (matching upstream `#2892` 8 `ConstantInfo` kinds):**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` (and its corpus mirror if present under `publish/aletheia-corpus/`) so the Lean declaration scanner ALSO captures `axiom` and `opaque` declarations alongside `theorem|lemma|def|abbrev|structure|inductive|class|instance` (and verify `0644` file mode on written JSONL).
   - Add a unit test covering `axiom` and `opaque` declarations, and re-run 3-mode parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) to confirm all tests pass identically!

2. **Check live GitHub CI status for `Moissanite-Labs/quant#218` and `Moissanite-Labs/weft#557` + update `UPSTREAM_1337_CROSSPOLLINATION_POST.md`:**
   - Run `gh pr checks 218 --repo Moissanite-Labs/quant` and `gh pr checks 557 --repo Moissanite-Labs/weft`.
   - In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/UPSTREAM_1337_CROSSPOLLINATION_POST.md`, update any reference to `Moissanite-Labs/weft#556` to `Moissanite-Labs/weft#557` (the clean DCO-signed PR). Also ensure our description of adopting `#2892`'s scan reflects capturing `axiom` and `opaque` accurately.
   - Re-run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/UPSTREAM_1337_CROSSPOLLINATION_POST.md` and confirm exit `0`, `0` failures, `0` warnings!
   - Confirm zero `/home/<user>` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Track S*`), zero model/CLI/vendor names, and exact closing line `> Automated posting by agentic team with human oversight.`. Do NOT run `gh issue create` (coordinator executes the standalone post).

3. **Register `LPI-358` in living ledgers (strict WIP `<=25`):**
   - `LPI-358` is already in `cartography/PI_INBOX.jsonl`. Add its entry to `cartography/PI_IDEAS_LEDGER.md` (`ALIVE` — Scale-Dependent Sign Reversals & Continuous<->Discrete Alternation Towers across ML, physics, quantum measurement, and geometry; exact operators: multi-scale competing kernels, non-normal transient/quantization flips, U-shaped micro+macro rounding window $\Phi(R)$, Pontryagin duality + Englert $\mathcal{D}^2+\mathcal{V}^2\le 1$ fiber-quotient split).
   - Add `LPI-358` to `cartography/EXPERIMENTATION_QUEUE.md` AND archive 1 completed/closed row 1-for-1 (e.g. `LPI-354` once ready, or any already-merged Wave 2 row) so open WIP stays strictly `<=25`!
   - Append SHA-256 preregistration for `LPI-358` (`BRIEF_lpi358_scale_reversal_duality.md`) to `verification/AUDIT_LOG.md`.
   - Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` and confirm `HEALTHY`, `K-09 PASS`, `WIP<=25`.

4. **Write compact `<=20L` receipt** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_1337_dec25/LPI354_PATCH_AND_LPI358_LEDGER_RECEIPT.md`.
