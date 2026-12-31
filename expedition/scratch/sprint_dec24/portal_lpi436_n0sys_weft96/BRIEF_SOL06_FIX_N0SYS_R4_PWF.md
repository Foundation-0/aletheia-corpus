# SOL-06 · Close All 6 Material P1s & 14 Minor P2s From Blinded R4 PASS_WITH_FIXES Audit of `n0sys_phase1_work`

## Primary Audit Report (Read Every Single Line Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_OPUS86_N0SYS_PHASE1_R4_VERDICT.md`

Note: The blinded R4 audit ALREADY confirmed **`P0: 0`** (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:6 | P2:14`).

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`.

## Mission
Resolve EVERY SINGLE finding in `AUDIT_OPUS86_N0SYS_PHASE1_R4_VERDICT.md` (`P1-1..P1-6` and all 14 `P2` items) cleanly in BOTH the main engine and independent model, with adversarial regression tests and real engine mutants:
1. **`P1-1` (Attacker's own withdrawn proof closure):** Propagate proof-closure withdrawal through attackers and counter-attackers identically in BOTH `n0sys/adjudicate.py` and `n0sys/independent_checks.py`! Add explicit regression tests for BOTH Counterexample A (`R depends_on P, X retracts P, R refutes T`) AND Counterexample B (`R refutes T, C refutes R, C depends_on P, X retracts P`).
2. **`P1-2` (Re-recording a claim removing an uncontested refutation):** Fix re-recording semantics so an existing uncontested refutation is NEVER erased/bypassed by re-recording; add explicit regression test.
3. **`P1-3` (Runner reporting `verified` for a certificate unrelated to the node's claim):** Bind certificate verification strictly to the target node's exact claim/statement so an unrelated valid certificate is rejected cleanly; add explicit regression test.
4. **`P1-4` (Accepted write permanently disabling the graph):** Prevent any accepted write from putting the graph into a permanently broken/unreadable state (validate atomically BEFORE commit/append!); add explicit regression test.
5. **`P1-5` (Two-node disagreement between independent model and engine hidden from parity test):** Resolve the exact two-node semantic discrepancy between `n0sys/independent_checks.py` and `n0sys/adjudicate.py` AND expand the parity harness so such two-node graphs ARE exercised and compared!
6. **`P1-6` (Honest mutation coverage & real guard mutations):** Fix mutation accounting so coverage is stated honestly without inflation, and add real implementation mutants targeting the exact guards identified in `P1-6` (including the new `P1-1..P1-5` guards!), keeping `0` crash-as-kill!
7. **All 14 `P2` items:** Resolve every single P2 cleanly.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B scripts/run_r4.py --write` -> exit 0.
2. `python3 -I -B scripts/run_r4.py --check`, `python3 -I -O -B scripts/run_r4.py --check`, and `python3 -I -B -W error scripts/run_r4.py --check` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes during `--check`!
3. Confirm `--check` passes on a genuine `chmod -R a-w` (`0444`/`0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
4. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering complete file inventory.
5. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict $(find . -name '*.md' | sort)` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
6. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
7. Do NOT push to GitHub or open a PR yet (shipping happens right after receipt check!).
8. Write a concise `<= 26`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SOL06_FIX_N0SYS_R4_PWF_RECEIPT.md` mapping `P1-1..P1-6` and `P2-1..P2-14` to `file:line`, plus exact check/mutation counts, 3-mode R4 stdout SHA, `SHA256SUMS.txt` count/SHA, `apros 0/0`, and `PYCACHE=0`.
