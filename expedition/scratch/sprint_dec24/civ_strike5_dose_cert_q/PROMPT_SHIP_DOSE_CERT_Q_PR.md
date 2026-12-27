# Clean Hygiene P1 & Ship Verified DoseCert-Q PR to [REDACTED_SECRET:private_org_ref]

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

## Context
Our independent blinded cross-family mathematical & security audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike5_dose_cert_q/deliverable/` passed **100% of math, ODE enclosure soundness, zero-shared-code independence, and parser security checks**!
It flagged ONLY one trivial naming hygiene item + one path note before shipping:
1. Replace the internal shorthand `R4` in `FINDINGS.md:31` (`"All three R4 modes..."` -> `"All three Python interpreter modes (-I -B, -I -O -B, -I -B -W error)..."`) and rename key `r4_sha256` -> `mode_parity_sha256` in `mutation_tests.py:150` (and verify `grep -rnE '\bR4\b|r4_'` returns 0 matches!).
2. Update command paths in `README.md` so commands work cleanly directly from `studies/dose-cert-q/` (instead of assuming a `deliverable/` subdirectory).

## Steps
1. **Clone/Update `[REDACTED_SECRET:private_org_ref]`:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/ship_dose_cert_q_pr` on latest `main`, create branch `feat/dose-cert-q-exact-rational-pkpd`.
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike5_dose_cert_q/deliverable/.` into `studies/dose-cert-q/`.
2. **Apply the Two Hygiene Fixes & Re-Verify Inside `studies/dose-cert-q/`:**
   - Fix `R4` -> explicit Python interpreter modes in `FINDINGS.md` and `r4_sha256` -> `mode_parity_sha256` in `mutation_tests.py`.
   - Fix `deliverable/` relative paths in `README.md` so all documented commands run cleanly from `studies/dose-cert-q/`.
   - Run `check_dose_certificate.py` across all 3 interpreter modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical JSON output + SHA-256!
   - Run `python3 -I -B mutation_tests.py` and confirm `58/58` mutations killed, `0` false accepts, `0` crashes!
   - Regenerate `SHA256SUMS` over all files in `studies/dose-cert-q/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100% (`0` `__pycache__`).
   - Verify `verify_apros_gate.py --dupes --strict` returns `0/0` on `studies/dose-cert-q/README.md` and `studies/dose-cert-q/FINDINGS.md`.
   - Check `.github/workflows/` in `[REDACTED_SECRET:private_org_ref]` to ensure the PR passes CI cleanly (just like `#23` and `#24`!).
3. **Draft PR Body (`apros 0/0` MANDATORY) & Open PR:**
   - Write crisp, honest, Raz-voice PR description in `/tmp/ship_dose_cert_q_pr_body.md` summarizing the 4 exact-rational synthetic ODE systems (saturable phenytoin linear-scaling blindness at 120 h + jitter-box contraction; vancomycin 2-compartment AUC24 renal box `[430.06, 545.66]` vs corner `[674.70, 691.17]`; competitive metabolism DDI; Bergman glucose-insulin), explicit synthetic-ODE / non-medical-advice scope disclaimer, `9/9` certificates, `58/58` mutations killed, `3x` mode-parity SHA-256, and footer `> Automated posting by agentic team with human oversight.`.
   - Verify `verify_apros_gate.py /tmp/ship_dose_cert_q_pr_body.md --dupes --strict` -> `0/0` PASS!
   - Commit, push branch (standalone `git push`), open PR on `[REDACTED_SECRET:private_org_ref]`, fetch live PR body back & verify `verify_apros_gate.py --dupes --strict` `0/0` PASS, and check CI status!
4. **Write Receipt (`<=15` lines):**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike5_dose_cert_q/PR_SHIP_RECEIPT.md` with Live PR URL, commit SHA, `SHA256SUMS` count, mode-parity SHA-256, mutation kill count, live `apros 0/0`, and CI status.
