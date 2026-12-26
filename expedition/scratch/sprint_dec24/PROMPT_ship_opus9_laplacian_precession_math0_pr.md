# Task: Ship Verified D4 9-Point Isotropic Laplacian, Spherical Precession & Carrier Demodulation Lean 4 Study to `Foundation-0/math0` PR (Off-Gemini Mechanical Shipper)

## Objective
Package and open a clean PR on `Foundation-0/math0` (`main` base) containing the verified study at:
- Source package: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_laplacian_precession_lean/`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_LAPLACIAN_PRECESSION_RECEIPT.md`
- Target path in `Foundation-0/math0`: `studies/d4-isotropic-laplacian-and-spherical-precession/`
- Branch name: `feat/study-d4-isotropic-laplacian-and-spherical-precession`

## Strict Packaging & Verification Protocol
1. Work in a fresh isolated clone/worktree of `Foundation-0/math0` inside your CWD (`origin/main` base). NEVER edit existing repos under `$HOME/Projects/`.
2. Copy the study files into `studies/d4-isotropic-laplacian-and-spherical-precession/` (excluding `.lake/`, `__pycache__/`, or temporary scratch files). Verify `WEIGHTS=0`, `0` build caches, `0` `__pycache__`.
3. **External Prose & Hygiene (`apros` gate):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Polish `README.md`, `PROOFS.md` (if present), commit message, PR title, and PR body to pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --check-code <file>` with **exit 0, 0 errors, 0 warnings**.
   - Enforce ZERO `/home/<user>` paths, ZERO internal tracking IDs (`Track S*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `AUDIT-*`, `#45xx`), ZERO model/vendor/CLI names, ZERO em dashes (`—`). British spelling, crisp Raz prose, faithfully preserving ALL qualifications (including `zero_precession_moving_field`, `implicit_midpoint_can_escape`, `alignment_independent_of_precession`, `no_sixth_order_isotropy`, `nine_point_unique`, `ninePoint_euler_iff`, `area_rate`, and the carrier-demodulation drift term `-i sin(omega)(Psi_{t+1}-Psi_{t-1})`).
   - End the PR body with `> Automated posting by agentic team with human oversight.`.
4. **Independent Re-Verification inside the Committed Tree:**
   - Re-verify Lean 4 (`lake build` with warnings as errors, `leanchecker` one module per process for all 8 modules, and axiom audit matching `327` declarations / `146` named theorems, only `propext`, `Classical.choice`, `Quot.sound`, `0` `sorry`/`admit`/`native_decide`/custom `axiom`). Use existing `.lake` cache outside the committed tree so build is fast, and verify zero `.lake` files in `git status`.
   - Re-run the Python oracle in all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical output matching committed `certificate.json` (`0` bare asserts, `0` float literals, `0` `__pycache__`).
   - Refresh and verify `sha256sum -c --strict SHA256SUMS` after any README/PROOFS edits!
5. **Commit, Push & Open PR** against `Foundation-0/math0` `main`, confirm remote PR head matches local commit SHA and live PR title/body match the `apros`-checked files.
6. **Zero GPU usage.**

## Deliverable
Write a crisp receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS9_LAPLACIAN_MATH0_PR_SHIP_RECEIPT.md` with PR URL, branch, commit SHA, `SHA256SUMS` count/manifest SHA, `apros` gate result, Lean/kernel replay summary, and 3-mode oracle parity result.
