# Close All Blinded Audit Findings (P0:0 | P1:3 | P2:15) & Reseal: Polarizable Vacuum / 6D KK de Sitter / Algebraic Frame / Thermodynamic Ledger Study

## Authoritative Inputs (Read In Full First!)
1. Blinded audit verdict (`P0: 0 | P1: 3 | P2: 15`, `8e714fffdef6`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS122_PV_KK_DESITTER_R1_VERDICT.md`
2. Target 9-file bundle directory (CWD):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/polarizable_vacuum_kk_de_sitter_exact_audit/`
3. Mandatory external writing skill (`apros`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mission
Close EVERY SINGLE finding (`P1-1`, `P1-2`, `P1-3`, and ALL `15` `P2` findings) cleanly and rigorously with ZERO shortcuts:
1. **`P1-1` (Timeout reaping + nested session orphan control):**
   - Implement a real live descendant-sleeper timeout-reaping control in the harness/mutation suite: spawn a child process that spawns a grandchild sleeper (and ensure process-group reaping works properly without leaving orphans, even under nested session/process-group behavior), verify timeout kills the entire process group AND confirm the grandchild PID is dead afterward!
2. **`P1-2` (Make every primary mutant genuinely test a derivation):**
   - Replace any superficial constant/tautological mutants so EVERY paired semantic mutation exercises a real mathematical derivation (series reversion, deflection integral recurrence, quartic/cubic discriminant & $\mathbb{Q}(\sqrt{5})$ barrier derivation, Zauner SIC-POVM Gram/Welch algebra, finite-field factoring / icosahedral adjacency trace, Landauer/Carnot inequality derivation) and fails with `crash_as_kill == 0`!
3. **`P1-3` (Eliminate typed constants claimed as "independently recomputed"):**
   - Ensure every certificate field claimed as independently recomputed is genuinely derived from first principles in BOTH `verify_pv_kk_audit.py` and `independent_oracle.py` using distinct exact algorithms (zero shared code, zero typed lookup tables masquerading as derivations)!
4. **ALL `15` `P2` findings:** Close every single P2 in code, certificates, and prose (`README.md`, `MANUSCRIPT.md`).
5. **Hard Invariants (ZERO Compromise):**
   - Exact 9 files (zero extra files, `PYCACHE=0` via `PYTHONDONTWRITEBYTECODE=1`).
   - 100% exact `int` / `from fractions import Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float` rejection).
   - Zero internal IDs, vendor/model/CLI names, personal/poster labels, or `/home/` paths anywhere in the 9 files.
   - `apros --dupes --strict` MUST exit 0 with `0 failure(s), 0 warning(s)` on BOTH `README.md` and `MANUSCRIPT.md`.
6. **Final Seal & Replay Verification:**
   - Run `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --seal`.
   - Run 3-mode byte-identical stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` (0B stderr each).
   - Run a `0444/0555` read-only copy replay inside `/dev/shm/ro_pv_kk_check` (matching the exact same stdout SHA-256, then `chmod -R u+w` and delete `/dev/shm/ro_pv_kk_check`).
   - Confirm `sha256sum -c SHA256SUMS.txt` (`8/8 OK`), `PYCACHE=0`, and exact `9` files.
7. Write a concise `<=28`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/FIX_PV_KK_DESITTER_R1_RECEIPT.md`
   listing closure of `P1-1..P1-3` + all `15` `P2`s, `apros 0/0`, `8/8 SHA`, 3-mode + RO copy shared stdout SHA-256, mutation & crash-as-kill=0 counts, descendant-sleeper PID-death proof, and `PYCACHE=0`.
