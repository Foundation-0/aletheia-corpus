# SOL-22 · Close All 12 Blinded Audit Findings (`4 P1 + 8 P2`) on `qec_g1_compression_and_qutrit/`

## Primary Sources (Read In Full First!)
1. Full blinded R1 audit report (`PASS_WITH_FIXES | P0:0 | P1:4 | P2:8` — close EVERY SINGLE FINDING!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_OPUS95_QEC_G1_QUTRIT_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_g1_compression_and_qutrit/`
3. Source reference for exact attribution of the prior duals / citations (P1-4 — read-only lookup; zero internal tracking IDs in bundle!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 5) and any merged `qec` study under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/studies/`.
4. External writing discipline (MANDATORY for ALL `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Exact Fixes Required (Close ALL 4 P1s & ALL 8 P2s!)
- **P1-1 (Non-diagonal multi-site Weyl phase coverage):** Add exact non-diagonal projectors (including complex off-diagonal entries, e.g. qubit Bloch vector `(2/3, 2/3, 1/3)` giving exact rational Pauli expectations, a qutrit projector onto `(|0> + |1>)/sqrt(2)` whose density matrix has exact `1/2` entries, and an off-diagonal complex-phase qutrit projector with exact Eisenstein/Gaussian-rational entries!) so the multi-site Weyl alternating phase is genuinely exercised in BOTH `verify_qec_g1.py` and `independent_oracle.py`, and add explicit mutants (including `-2 * alternating(x, y) -> +2 * alternating(x, y)`) that are killed by live mathematical checks!
- **P1-2 (Paired source-logic mutants killed by mathematical check, NOT digest diff):** Define a paired fault list implemented in BOTH engines, require source-logic mutants to be killed by a live mathematical check failure (distinct from stored-certificate digest mismatch!), cross-check mutant output against the other engine's live computation, and report mathematical kills separately from certificate-tamper refusals!
- **P1-3 (Remove internal tracking vocabulary from public code & prose):** Remove the internal prefix scanner list (`ASTRA`, `OPUS`, `AUDIT`, `SOP`, `LPI`, `SOL`, `W18`, `W19`, `CS`, `EXP`, `#509`, etc.) from `verify_bundle.py:30-32`, AND replace `"N0 attribution"` and `"math0 study"` in `MANUSCRIPT.md` and `README.md` with plain, self-contained mathematical descriptions!
- **P1-4 (Complete attribution & citations):** Cite Schrijver, Gijswijt-Schrijver-Tanaka, Rains, and the exact source of the three binary duals cleanly at point of use (and in the reference list with pinned commit SHA or exact bibliographic citation where applicable); give a source per table row in the "Published result reproduced" column, and explicitly separate prior results from this note's new contribution (direct G1 tensor-compression necessity proof + qutrit relaxation).
- **P2-1..P2-8:** Read lines 50-85 of `AUDIT_OPUS95_QEC_G1_QUTRIT_R1_VERDICT.md` in full and close EVERY SINGLE P2 item completely (including all symbol disambiguations in P2-1 and every code/hygiene/portability/edge-case item in P2-2..P2-8)!

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode parity:
   - `python3 -I -B verify_bundle.py --write` -> exit 0.
   - `verify_bundle.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` temp copy!) AND test relative `--root` AND symlinked `--root` refusal!
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (PR shipper runs next!).
3. Write a concise `<= 24`-line receipt mapping ALL 12 findings (`P1-1..4`, `P2-1..8`) to exact fixes + exact 3-mode stdout SHA256, `SHA256SUMS.txt` count, separate mathematical `source_logic_kills` vs `certificate_tamper_refusals` & `crash_as_kill=0`, `apros 0/0`, `0444` RO + symlink-root check, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL22_FIX_QEC_G1_QUTRIT_PWF_RECEIPT.md`
