# Independent Blinded Verification Audit — 67 Brouwer Coding-Table Upper-Bound Improvements

You are an independent adversarial auditor verifying an untrusted submission package before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify any file inside the source directory! Copy it to `$HOME/.cache/aletheia-snaps/audit_brouwer67/` (`chmod -R u+w` on cleanup, delete completely before finishing!).

## Package Under Audit
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/deliverable`
- Archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/deliverable.tar.gz`

## Mandatory 7-Point Adversarial Audit Checklist
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` exits 0 (`35/35`) in the sandbox copy AND after extracting `deliverable.tar.gz`. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk in `deliverable/`.
2. **Independent Zero-Shared-Code Mathematical & Computational Audit:**
   - Independently check the dual/upper-bound certificates for ALL 32 constant-weight and 35 unrestricted Brouwer table cuts (write a fresh independent Python script checking exact integer/rational inequalities with zero shared code).
   - Run the package's C++ and 3-mode Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm all 16 corruption/tamper tests reject.
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):**
   - Confirm `lean-toolchain` is `v4.37.1`, ONLY `Init` imported (NO Mathlib, NO `sorry`, NO custom `axiom`), run `lake build --wfail` (`RC=0`), inspect `#print axioms`, and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`) on all Lean modules/replays.
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside the sandbox's `lean/` directory!
4. **Honest Scope Check:** Confirm `README.md` and `RESULTS.md` honestly state baselines, caveat the 35 unrestricted bounds against earlier literature, and keep global priority open.
5. **External Prose & Hygiene Gate:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` on all public Markdown docs (`0` failures, `0` warnings). Scan all files in `deliverable/` for `/home/`, `/Users/`, internal IDs (`LOCAL26`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), or secrets (`0` hits).
6. **Clean Teardown:** Remove `$HOME/.cache/aletheia-snaps/audit_brouwer67/` completely (`chmod -R u+w` first) and confirm the source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched.
7. **Verdict Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/AUDIT_FLASH_LOCAL26_VERDICT.md` (`<= 35 lines`) with explicit `7/7 PASS` or `FAIL` table, exact counts, `SHA256SUMS` digest, and any defects found.
