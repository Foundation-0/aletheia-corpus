ALETHEIA-SCOPE: pure-lean
# Surgical Pure-Init Lean 4.37.1 Completion: CoreCertKernelV2 (Tier-1 K-9, K-10, K-11a, K-12)

## Working Directory & Existing Progress
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1`
- You already wrote strong pure-`Init` Lean 4.37.1 drafts in `scratch/`:
  - `scratch/K9.lean` (28 KB, 36 theorems)
  - `scratch/K11a.lean` (18 KB, 48 theorems)
  - `scratch/Probe3.lean` (7.1 KB, 14 theorems), `scratch/Probe2.lean` (9.2 KB), `scratch/Probe1.lean`, `scratch/Cal1.lean`
  - `scratch/gap_rows.lean.txt` (8.2 KB), `scratch/family_design.py`, `scratch/landau_design.py`, `scratch/opcount.py`
- The previous run stopped right as you were drafting the Landau Tier-1 kernel while waiting for the serialized Lean lock.

## Mission (Pure-Init Lean 4.37.1 Only — Finish, Build, Certify & Write Report)
1. **Complete & Assemble `CoreCertKernelV2.lean` (Pure-`Init` Lean 4.37.1):**
   - Finish the remaining Tier-1 kernel sections (`K-9` integer/rational certificate family, `K-10` Landau rational-knot concave-segment & moment caps, `K-11a` gap-row verifier, `K-12` unified Tier-1 theorem surface — or clean modular submodules imported by `CoreCertKernelV2.lean`).
   - Strict Lean 4.37.1 soundness rules:
     - Imports ONLY `Init` (and local pure-`Init` submodules in the same package; zero Mathlib, zero external deps).
     - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`.
     - Every nontrivial bound proved by genuine structural/algebraic proof or kernel-checked exact arithmetic (`decide` / `rfl` / `omega` ONLY on verified finite predicates, never `native_decide`).
2. **Serialized Build & `leanchecker --fresh` Verification:**
   - Acquire `$HOME/.cache/aletheia-pools/lean.lock` via `flock` before invoking `lake build` or `leanchecker --fresh`.
   - Confirm `lake build` succeeds with `RC=0` and `$HOME/.local/bin/leanchecker --fresh CoreCertKernelV2` (and every submodule) exits `RC=0` with zero warnings or custom axioms.
   - If you include any Python witness-generation/replay helper, verify 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s).
3. **Final Report & Receipt:**
   - Write `OPUS_STRIKE05_REPORT.md` (concise theorem inventory, exact proven bounds, honest scope/limitations, file paths, Lean toolchain SHA, theorem count, `leanchecker --fresh` RC, and 3x R4 hashes) in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1/`.
   - Do NOT push to GitHub yourself (a dedicated verification/packaging step handles git & PR creation); leave the workspace clean with zero background processes running on exit.
