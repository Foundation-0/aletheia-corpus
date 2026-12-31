# VIBE-FLASH-FIX-A27-6-11 · Close 2 Hygiene P1s & 3 P2s From Blinded R2 PASS_WITH_FIXES Audit

## Primary Audit Report (Read In Full Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA101_A27_6_11_R2_VERDICT.md`

Note: The blinded R2 audit ALREADY confirmed **`P0: 0`** and mathematical soundness of **`A(27, 6, 11) <= 65,719`** + all 15 axiom-free Lean theorems (`VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:3`). Only 2 release-hygiene P1s and 3 minor P2s remain!

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/a27_6_11_exact_record/`.

## CRITICAL SAFETY RULE
NEVER invoke `leanchecker --help` (Lean 4.37.1 ignores `--help` and replays the entire toolchain using 16 GB RAM!). Use ONLY exact `lean` / `Lean.Replay` invocation already used in `run_r4.py` / `A27_6_11.lean`.

## Mission
Resolve EVERY remaining finding cleanly:
1. **`P1-1` (`probe_release.py` read-only permission inheritance):** Ensure disposable copies created by `probe_release.py` are made writable (`chmod` owner-write recursively inside the temp copy dir!) before overwriting target files in tampering tests, so `probe_release.py` passes cleanly even when invoked from a `chmod -R a-w` read-only release tree (`0444` files / `0555` dirs)! Explicitly test `probe_release.py` against a real `0444`/`0555` read-only temp copy!
2. **`P1-2` (Complete host-path & internal-ID rejection):** Expand the release-wide hygiene scanner in `run_r4.py` (and its refusal probes in `probe_release.py`) to close every exact gap identified in `P1-2` of `AUDIT_ASTRA101_A27_6_11_R2_VERDICT.md`.
3. **`P2-1` (Fresh Lean replay reproducibility from supplied commands):** Document and verify the exact standalone fresh `Lean.Replay` command in `README.md` (and/or `run_r4.py`) so any reader can reproduce the fresh replay directly from the supplied commands.
4. **`P2-2` (Mutation category honesty):** Separate the bookkeeping mutation cleanly out of the mathematical mutation count (update `mutate_a27_6_11.py`, `MANUSCRIPT.md`, `README.md` counts accurately!).
5. **`P2-3` (Division hygiene wording):** Make the division hygiene wording exact as noted in `P2-3`.

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write` -> exit 0
2. `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, `python3 -I -B -W error run_r4.py --check` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA mutations during `--check`!
3. Test `python3 -I -B probe_release.py` BOTH directly AND from a genuine `chmod -R a-w` (`0444`/`0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
4. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering complete file inventory.
5. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
6. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
7. Do NOT push to GitHub or open a PR yet (we will ship right after confirming receipt).
8. Write a concise `<= 22`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/VIBE_FLASH_FIX_A27_6_11_RECEIPT.md` mapping `P1-1`, `P1-2`, `P2-1..P2-3` to `file:line`, plus exact 3-mode R4 stdout SHA, `probe_release.py` RO-copy result, `SHA256SUMS.txt` count/SHA, `apros 0/0`, and `PYCACHE=0`.
