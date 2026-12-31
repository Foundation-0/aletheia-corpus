# SOL-05 · Close All 15 Blinded R3 Audit Findings in `n0sys_phase1_work` (P0:1, P1:4, P2:10)

## Primary Audit Report (Read Every Single Line Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_OPUS82_N0SYS_PHASE1_R3_VERDICT.md`

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`.

## Mission
Resolve EVERY SINGLE finding in `AUDIT_OPUS82_N0SYS_PHASE1_R3_VERDICT.md` (`P0-1`, `P1-1..P1-4`, and all 10 `P2` items) cleanly, honestly, and with zero regressions:
1. **`P0-1` (Transfer adjudication under target assumption context):** Fix BOTH `n0sys/adjudicate.py` AND `n0sys/independent_checks.py` (and docs/contract) so transfer adjudication re-checks the source endpoint's closure against refuters/conflicts that become active under the destination's assumption context (`D`'s assumptions), rejecting the exact `S={N}, D={N,H}, R={H} refutes S` counterexample! Add explicit adversarial regression tests in Phase 1 + independent checks covering this exact counterexample and its positive/counter-refuted variants.
2. **`P1-1` (Duplicate worklist entries producing false `refuted`):** Deduplicate/guard worklist entries cleanly in `n0sys/adjudicate.py` and `n0sys/independent_checks.py` so repeated/duplicate nodes never falsely trigger `refuted`; add explicit regression tests.
3. **`P1-2` (Both reference models in `verify_phase0.py` contradicting the contract):** Align both reference models and contract precisely so every stated invariant matches both implementations and docs.
4. **`P1-3` (Mutation suite quality — eliminate expected-value-only flips, test genuine critical engine mutants):** Replace/augment expected-value-only flips with genuine semantic mutations to the core adjudication/transfer/deduplication/gate/assumption-context engine logic (including mutants that disable the new `P0-1` target-context refuter check and `P1-1` dedup guard!), while preserving zero crash-as-kill controls (unexpected exceptions NEVER count as semantic kills!).
5. **`P1-4` (Sealed fixture descriptions stating false results):** Audit every sealed fixture description/prose claim against actual computed verdicts and fix every discrepancy cleanly.
6. **All 10 `P2` items (`P2-1..P2-10`):** Resolve every single P2 cleanly.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. Run `python3 -I -B scripts/run_r4.py --write` -> exit 0.
2. Run `python3 -I -B scripts/run_r4.py --check`, `python3 -I -O -B scripts/run_r4.py --check`, and `python3 -I -B -W error scripts/run_r4.py --check` -> ALL exit 0, byte-identical stdout, empty stderr, AND confirm `--check` is 100% read-only (zero mtime/SHA changes to any file, certificate, or receipt!).
3. Verify `sha256sum -c SHA256SUMS.txt` -> 100% OK covering the complete file inventory.
4. Verify `apros` strict gate across EVERY `.md` file in the bundle:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict $(find . -name '*.md' | sort)` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs like `LPI-*`/`SOL-*`/`OPUS-*`/`SOP-*`, zero `/home/` paths, zero `@`-mentions).
5. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
6. Do NOT push to GitHub or open a PR yet (blinded R4 cross-family audit comes next).
7. Write a concise `<= 28`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SOL05_FIX_N0SYS_R3_RECEIPT.md` mapping `P0-1`, `P1-1..P1-4`, and `P2-1..P2-10` to exact `file:line`, plus exact test/mutation counts, 3-mode R4 stdout SHA, `SHA256SUMS.txt` count/SHA, `apros 0/0`, and `PYCACHE=0`.
