# VIBE-PKG-HG-R4-CLEAN · Harden Sealed Hodge & Grothendieck Round 4 Bundle to 5-Rule PR-Ready R4 Standard

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hodge_grothendieck_r4_clean/` (copied cleanly from the completed Round 4 study; read `FINAL_ROUND4_RECEIPT.md` in `../vibe_swarm_hodge_grothendieck_r4/` for reference if needed, do NOT modify `../vibe_swarm_hodge_grothendieck_r4/`).

## Mission (Enforce ALL 5 Hardened R4 Rules & Zero-Warning `apros` Gate!)
The 8-file mathematical core is ALREADY verified (471 adversary checks across Vectors 1–3). Harden this bundle cleanly so it passes a hostile blinded cross-family audit on R1 with ZERO P0/P1 defects:
1. **Rule 1 — Strictly READ-ONLY `--check` (and default) mode:**
   - Inspect `verify_hg_r4.py`, `independent_checks.py`, and `run_r4.py`: confirm `--check` (and default invocation without `--write`) NEVER writes, truncates, or touches ANY file, certificate JSON, receipt, or `SHA256SUMS.txt`!
   - Confirm `--check` fails cleanly if `hg_r4_certificates.json` or `R4_RECEIPT.json` is replaced with `{}` or `null` or tampered!
   - Confirm `--check` passes cleanly when run from a genuine `chmod -R a-w` (`0444`/`0555`) read-only copy! (If any refusal/tamper helper copies files into temp dirs, `chmod` the temp copy writable before writing so it works from `0444` sources!)
2. **Rule 2 — Genuine semantic mutants & ZERO crash-as-kill:**
   - Audit `mutate_hg_r4.py`: ensure EVERY mathematical mutant modifies underlying mathematical logic/coefficients/thresholds/certificates (NEVER test assertions or expected-value literals!).
   - Ensure unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, `AttributeError`, `NameError`, `SyntaxError`) NEVER count as semantic kills (`crash_as_kill` must be computed dynamically, NOT hardcoded to `0`, and verified with explicit injected-exception classifier controls!).
3. **Rule 3 — Complete `SHA256SUMS.txt` inventory & canonical non-null `R4_RECEIPT.json`:**
   - Ensure `SHA256SUMS.txt` covers EVERY file in the directory (except `SHA256SUMS.txt` itself), including `README.md`, `MANUSCRIPT.md`, `STUDY_REPORT.md`, `R4_RECEIPT.json`, `hg_r4_certificates.json`, and all `.py` scripts, and `run_r4.py --check` rejects unlisted/extra files or missing/mismatched digests!
4. **Rule 4 — Host-path & internal-ID cleanliness scanner + refusal tests:**
   - Ensure `run_r4.py` scans every tracked text/code/markdown file in the bundle for `/home/`, `/Users/`, and internal IDs (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`, `@`-mentions, swarm/agent names like `adversary-oracle`/`vector1-nonexch-sdp`/`r4-verifier`/`lead` in public prose!) and rejects violations!
   - Scrub ANY internal swarm/board-note jargon (like `seq 93`, `board note`, `adversary-oracle`, `Astra`, `Round 4` swarm jargon, etc.) cleanly out of `MANUSCRIPT.md`, `STUDY_REPORT.md`, `README.md`, and code comments — preserve 100% of the exact mathematical results, honest errata/convention notes, and partial-status caveats in clean standalone mathematical prose!
5. **Rule 5 — Add `README.md` & hit `apros --dupes --strict 0/0` across ALL `.md` files:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Add a crisp verification-first `README.md` (with exact reproducible commands and scope table).
   - Break up all `A8 paragraph-too-long` (>420 char) paragraphs in `MANUSCRIPT.md` and `STUDY_REPORT.md` (preserving every single theorem, formula, number, and honest scope caveat intact!), remove any em/en dashes or spaced `--`, and confirm:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md`
     exits 0 with **`0` failures, `0` warnings**!

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write` -> exit 0
2. `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, `python3 -I -B -W error run_r4.py --check` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes during `--check`!
3. Test `python3 -I -B run_r4.py --check` inside a genuine `chmod -R a-w` (`0444`/`0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
4. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering complete inventory.
5. `apros --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md` -> **`0` failures, `0` warnings**!
6. `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
7. Do NOT push to GitHub or open a PR yet (blinded cross-family audit comes next!).
8. Write a concise `<= 22`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HG_R4_CLEAN_PKG_RECEIPT.md`.
