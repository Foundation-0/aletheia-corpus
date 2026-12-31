# Close All 6 P1 Oracle-Coverage Gaps & 4 P2 Polish Items in `exact_equilibrium_finite_reconstruction_observer_inversion`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_QWEN135_SOL49_VERDICT.md` IN FULL.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/exact_equilibrium_finite_reconstruction_observer_inversion`.
(DO NOT cite internal audit IDs, filenames, or model names in the public bundle!)

## Mandatory Closures (from `AUDIT_QWEN135_SOL49_VERDICT.md`, `P0: 0 | P1: 6 | P2: 4`)
1. Close ALL 6 `P1` items in `independent_oracle.py` so it genuinely recomputes EVERY published certificate value from first principles with zero dead code and zero copied/hardcoded shortcuts:
   - P1-1: Actually compare/verify `R_w_got` (weighted min-norm inverse) against the certificate (eliminate dead code).
   - P1-2: Independently recompute `balanced_construction_cases` from scratch instead of copying from `cert`.
   - P1-3: Independently recompute and verify binary-shift `pi_xor` fields.
   - P1-4: Independently recompute `SL_2` `P` and `mu` from raw definitions instead of hardcoding `mu0_p01` / `mu1_p10`.
   - P1-5: Independently recompute and verify equal-fiber `P` matrix (`ef["P"]`).
   - P1-6: Independently reconstruct the isospectral matrices and verify the isospectral premise + `amp_C` from scratch instead of trusting certificate matrices.
2. Close ALL 4 `P2` items cleanly in `README.md`, `MANUSCRIPT.md`, and scripts.
3. Keep `mutate_equilibrium_observer.py` passing with `crash_as_kill=0`, `wrong_scorer=0`, zero floats, zero bare `assert`s.
4. Regenerate `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` (`8/8 OK`), and verify ALL gates:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
   - `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
   - 4-mode byte-identical parity of `verify_bundle.py --root . --check` under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`.
Return a <=12-line receipt with exact 4-mode stdout SHA-256, `8/8 OK`, mutation kill count, `apros 0/0`, and `LEAKS=0`.
