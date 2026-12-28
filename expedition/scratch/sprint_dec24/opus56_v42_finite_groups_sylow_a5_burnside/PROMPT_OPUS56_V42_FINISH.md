You are finishing the final verification, sealing, and reporting of `OPUS56_V42` (`FiniteGroupsSylow`) which completed almost all files before hitting its timeout at `01:15`.

EXECUTION RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).
- Pure mathematics / `Init`-only Lean 4.37.1 (`leanprover/lean4:v4.37.1`, `packages: []`).
- NEVER delete or rewrite working Lean modules unless a genuine check fails! Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/deliverable/` and `work/` first to see exactly what already passed and what remained.

STEPS TO COMPLETE & SEAL `deliverable/`:
1. Copy `deliverable/` to `/tmp/v42_final_check` (or run inside `deliverable/` then remove `.lake/` cleanly) and verify EVERY gate:
   - `lake build --wfail` exits 0 with 0 warnings.
   - `lake env "$HOME/.local/bin/leanchecker" --fresh -v FiniteGroupsSylow` exits 0.
   - `lake env lean AxiomAudit.lean` matches `axiom_audit.txt` (0 forbidden axioms; count exact public theorems & axiom-free theorems).
   - `lake env lean PrintVerdicts.lean` matches `lean_verdicts.txt`.
   - `NegativeControls.lean`: confirm EVERY false Lean claim is refused by the Lean kernel!
   - `src/verify_independent.py`: run in ALL 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirm byte-identical stdout matching `verifier_receipt.txt`, exit 0, `0` bare `assert`s, `0` floats, `0` shadowed nested loop vars, and verify tamper resistance on tampered copies (outside `deliverable/`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` -> MUST be `0/0` (fix any prose/em-dash/internal-ID/host-path/vendor-name hits cleanly while keeping Raz's voice!).
   - Confirm ZERO `.lake/`, ZERO `__pycache__/`, ZERO `*.pyc`, ZERO `*.log`, ZERO `/home/` host paths, ZERO internal IDs (`OPUS56*`, `V42`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor/CLI names, ZERO em dashes in `deliverable/`.
2. Remove `.lake/` and any `__pycache__` inside `deliverable/`, generate fresh `SHA256SUMS` covering EVERY file in `deliverable/` (excluding `SHA256SUMS` itself; ZERO `.lake/`, ZERO `.log`), and verify `sha256sum -c SHA256SUMS` exits 0!
3. Clean up `/tmp/v42_final_check` and `work/` if temporary, leaving `deliverable/` spotless and verified.
4. Write the concise final report (`<= 60` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v42_finite_groups_sylow_a5_burnside/OPUS56_V42_REPORT.md`
   summarizing exact theorem counts, axiom counts, `lake build --wfail` & `leanchecker --fresh` timings, Lean==Python parity counts across all fault codes, negative controls, tamper controls, 3-mode Python digest, `apros 0/0`, `SHA256SUMS` count & digest, all five pillars proved, and any brief items corrected or refined! Do NOT commit, push, or open a PR.
