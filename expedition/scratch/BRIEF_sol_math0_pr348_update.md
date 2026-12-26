# Brief: Push Tightened Scope Addenda & Certifying Linearizer (`dial_scheduler_ref.py`) to Open `Foundation-0/math0#348`

## Context
`Foundation-0/math0#348` (`projects/eim1-bronze-dial-scheduling/`) is OPEN on `Foundation-0/math0`. Our follow-up systems consultation (`61/61` checks, `3×` R4 byte-identical) proved that sorting the retimed schedule by issue time yields an **ordinary in-order program achieving the full `2.83×` speedup (`65 -> 23`) across `6,048/6,048` machines without split hardware queues**, proved `23` optimal in Lean 4, and tightened 6 exact scope conditions in `projects/eim1-bronze-dial-scheduling/README.md`.

## Inputs to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/IMPL_CONVERGENCE_NOTE.md` (`26L`, exact line numbers `L21, L27, L51, L81, L104, L113` for `math0#348`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/FINDINGS.md` (`35L`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/dial_scheduler_ref.py` (`48 KB`, `0` bare `assert`s, `3×` R4 PASS)

## Constraints
- **CPU-only, ZERO GPU, ZERO `lake build`** (`zeta24-replay.service` is active).
- **Strict Public Hygiene (`SOP-11b` / `SOP-24`):** ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `KG-*`), ZERO `/home/<user>` or username paths, ZERO model/vendor/CLI names in repo files or commit/PR prose, ZERO bare `assert`s, `verify_apros_gate.py --dupes` `0/0` on modified `README.md` AND PR comment! (Remember: `math0#348` is pure scheduling math — do NOT add ML/kernel internal project names to `math0#348`!)

## Exact Steps
1. Check out the head branch of `Foundation-0/math0#348` in a clean temporary worktree (`/tmp/math0-pr348-update`, removed cleanly after push!).
2. Apply the 6 exact scope tightenings from `IMPL_CONVERGENCE_NOTE.md` to `projects/eim1-bronze-dial-scheduling/README.md` (`L21`, `L27`, `L51`, `L81`, `L104`, `L113`) AND add a concise section documenting the **certifying in-order schedule linearizer** (`6,048/6,048` exact, `4,032/4,032` separate-port & `1,849/2,016` shared-port optimal, `B = P(a+b)`, `(#I, #O)` lossless counter pair, and `dial_scheduler_ref.py`).
3. Copy `dial_scheduler_ref.py` into `projects/eim1-bronze-dial-scheduling/dial_scheduler_ref.py` (fixing any hardcoded absolute path inside `dial_scheduler_ref.py` so it uses relative paths cleanly or skips missing register cleanly if absent — verify `3×` R4 `-I -B`, `-I -O -B`, `-I -B -W error` PASS with byte-identical stdout and `0` bare `assert`s inside the worktree!).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes projects/eim1-bronze-dial-scheduling/README.md` (must pass `0/0`) and scan the diff for `0` host paths / internal IDs / secrets.
5. Commit cleanly and push standalone (`git push`) to the `math0#348` branch, post a concise `apros`-verified update comment on `Foundation-0/math0#348` (once-per-thread automated-posting footnote if not already on thread), and remove `/tmp/math0-pr348-update`.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/MATH0_PR348_UPDATE_RECEIPT.md` (`<=25L`) with commit SHA, `3×` R4 stdout SHA-256, `apros 0/0`, and comment URL.
