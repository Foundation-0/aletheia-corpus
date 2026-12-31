# Resume & Finish Audit Polish + Reseal: Non-Abelian Bordered Butson Group Cores (`BH(15,12)` & `BH(17,12)`)

## Context
An earlier polish pass already edited `verify_bundle.py`, `verify_butson_nonabelian.py`, `independent_oracle.py`, and `mutate_butson_nonabelian.py` inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17/`
before hitting its wall-clock deadline prior to prose polish, `--seal`, and final replay!

## Authoritative Inputs
1. Blinded audit verdict (`P0: 0 | P1: 0 | P2: 12`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS114_BUTSON_NONABELIAN_R1_VERDICT.md`
2. Mandatory external writing skill (`apros`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mission (Work Fast & Clean!)
1. Read `AUDIT_OPUS114_BUTSON_NONABELIAN_R1_VERDICT.md` completely and inspect the 4 already-edited `.py` files + `README.md` + `MANUSCRIPT.md` to verify which of the 12 P2s are already closed and finish EVERY remaining P2 cleanly (do NOT undo already-completed fixes!).
2. Keep ALL strict invariants intact:
   - Exact 9 files (zero extra files, `PYCACHE=0` via `PYTHONDONTWRITEBYTECODE=1`).
   - Zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, `json.loads(..., parse_float=...)`.
   - Zero internal IDs, vendor/model/CLI names, or `/home/` paths anywhere in the 9 files.
   - `apros --dupes --strict` MUST exit 0 with `0 failure(s), 0 warning(s)` on `README.md` and `MANUSCRIPT.md`.
3. Run:
   - `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`
   - 3-mode byte-identical stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` (0B stderr each)
   - `0444/0555` RO copy replay inside `/dev/shm/ro_butson_check` (matching the exact same stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_butson_check`)
   - `sha256sum -c SHA256SUMS.txt` (`8/8 OK`) and confirm `PYCACHE=0` and exact `9` files.
4. Write a concise `<=25`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_BUTSON_NONABELIAN_R1_RECEIPT.md`
   listing: closure status of all 12 P2s, `apros 0/0`, `8/8 SHA`, 3-mode + RO copy shared stdout SHA-256, `BUNDLE_RECEIPT.json` counts (`crash_as_kill=0`, mutation rejections, wall times), and `PYCACHE=0`.
