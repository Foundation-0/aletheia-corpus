# Civilization Strike 19 — CarbonCert-Q (GPT-6.3-Astra Round 2 Continuation & Final Sealing)

Your previous Round 2 audit run timed out at 1560s right after updating `carbon_engine.py` (00:47) and `verify_carbon_certs.py` (00:48). Finish the remaining sealing and verification cleanly without redoing completed work!

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/deliverable/`
- Original R2 checklist: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/PROMPT_ASTRA_CARBON_CERT_Q_R2.md`
- `CUDA_VISIBLE_DEVICES=""` is set (CPU-only exact rational arithmetic via `fractions.Fraction` / `int`). Always run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B` and leave ZERO `__pycache__`.

## Exact Remaining Steps
1. Regenerate `certs/*.json` deterministically using the updated `carbon_engine.py` and verify `verify_carbon_certs.py` passes 100% with ZERO circular trust (and confirm `verify_carbon_certs.py` does NOT import `carbon_engine.py`).
2. Inspect and run `mutation_tests.py`: ensure `>= 180` distinct mutations covering ALL 4 certs PLUS explicit sabotaged-engine / verifier-fault negative controls achieve **100% kill rate** in BOTH **pinned** and **unpinned** (re-signed digest) modes!
3. Run `run_all.py`: verify AST hygiene (zero bare `assert`, zero float/complex literals/calls, zero banned modules), deterministic regeneration, three-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and fast runtime (`<= 45s`).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, then write/polish `deliverable/FINDINGS.md` (`<= 35` lines) and `deliverable/README.md` (honest model scope boundaries, exact rational results from your freshly regenerated certs, zero internal IDs like `Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`LPI-*`/`AUDIT-*`/`R4`/`Strike`/`Round`/`Wave`, zero `/home/` paths, zero em-dashes `—`).
5. Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits `0` (`0/0` PASS) on BOTH `deliverable/README.md` and `deliverable/FINDINGS.md`.
6. Clean any `__pycache__`, seal `deliverable/SHA256SUMS` covering EVERY deliverable file, and confirm `sha256sum -c SHA256SUMS` and `python3 -I -B run_all.py` BOTH pass 100%.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/AUDIT_ROUND2.md` with exact audit summary table and final line `VERDICT: PASS` or `VERDICT: FAIL`.
