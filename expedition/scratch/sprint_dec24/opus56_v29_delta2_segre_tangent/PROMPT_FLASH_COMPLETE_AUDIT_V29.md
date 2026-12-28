You are completing the computational verification, blinded 7-gate audit, `SOP-27` Why-Peel, and PR-ready packaging (**PR #104**, `Foundation-0/math0`: `studies/delta2-segre-tangent-cayley-obstruction/`) for `OPUS56_V29` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent`

### Context
The prior run (`OPUS56_V29`) already **completely proved and compiled** the entire 10-module, 27-theorem `Init`-only Lean 4.37.1 library in `deliverable/lean/` (`lake build --wfail` = 25 jobs, exit 0; `leanchecker --fresh -v Delta2SegreTangent` = exit 0; zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`; all 27 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`). It hit the 30-minute wall clock right as it began the computational classification in `work/` (`explore.py`, `coset.py`, `chk_key.py`, `explore3.py`).

### Your Tasks (Strict Scientific & Engineering Hygiene)
1. **Read Original Specification & Existing Artifacts:**
   - Read `PROMPT_OPUS56_V29_DELTA2_SEGRE_TANGENT_THEOREM.md`, all Lean files in `deliverable/lean/Delta2SegreTangent/`, and the draft scripts in `work/`.
   - Copy `deliverable/lean` to `/tmp/audit_v29_lean` (clean build without copying `.lake/`) and independently re-verify:
     - `lake build --wfail` (zero warnings, exit 0)
     - `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta2SegreTangent` (exit 0)
     - `#print axioms` on all 27 theorems strictly `[propext, Classical.choice, Quot.sound]`
     - `packages = []` in `lake-manifest.json`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`.
2. **Complete the Computational Classification & Independent Zero-Shared-Code Verification:**
   - Using the seeds in `deliverable/data/seeds/` (`atgl.fac`, `c3.fac`, `f444.fac`, `optf444.fac`, `path47.fac`, `f445.fac`, `optf445.fac`), finish the computational tasks requested in `PROMPT_OPUS56_V29_DELTA2_SEGRE_TANGENT_THEOREM.md` (notably testing `optf444` and the other `4×4` / `4×4×5` FMM schemes for `Δ=2` mod-4 lifting via the exact `F_2` isotropy/Cayley core criterion `not_secTan_two_iff` / `reach4_iff_core`, plus checking the exact `F_2` and `F_3` `2×2×2` censuses independently).
   - Write clean, deterministic, zero-bare-`assert` solver/analyzer (`deliverable/src/`) AND a **zero-shared-code independent verifier** (`deliverable/src/verify_independent.py`) that checks every computational claim/witness and every census count identically across all three Python flag modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - If you write C++, compile with `g++ -O3 -std=c++20 -Wall -Wextra -Werror`, fix ALL signed/unsigned `int*int -> size_t` widening and shift-amount CodeQL hazards, and do NOT leave compiled binaries inside `deliverable/`.
   - Save clean text/JSON receipts in `deliverable/results/` (NEVER commit `.lake/` or `__pycache__/`!).
3. **Assemble PR-Ready `deliverable/` (for PR #104 in `Foundation-0/math0`):**
   - **CRITICAL:** Delete `deliverable/lean/.lake` before hashing! Include `deliverable/.gitignore` ignoring `lean/.lake/` and `__pycache__/`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write a crisp, Raz-voice `deliverable/README.md` with zero em dashes, zero internal IDs (`OPUS56`, `V29`, `V28`, `V26`, `LOCAL*`, `CLOUD*`, `LPI-*`, `SOP-*`, `AUDIT-*`, `#45xx`), zero `/home/` paths, and zero agent/vendor names. Verify `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` passes `0/0`!
   - Include executable `deliverable/reproduce.sh` and `deliverable/SHA256SUMS` covering 100% of files in `deliverable/` (verify `cd deliverable && sha256sum -c SHA256SUMS` = 100% OK!).
   - Clean up `/tmp/audit_v29_lean` and any temp binaries before finishing.
4. **Write Three Required Summary Files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/`:**
   - `OPUS56_V29_REPORT.md` (complete theorems, exact mathematical novelty including `cayley_mod2_not_criterion` + `isotropic_iff_cayley_square` + `not_secTan_two_iff`, computational results on `optf444` / `4×4` / `4×4×5`, exact `SHA256SUMS` hash).
   - `SOP27_WHY_PEEL_OPUS56_V29.md` (rigorous recursive Why-Peel with T1–T4 false-bedrock sieve, explaining *why* characteristic 2 splits from odd primes via Artin-Schreier/Arf vs Legendre symbol on the Cayley hyperdeterminant, and what exact obstructions open next for `Δ = 3`).
   - `AUDIT_FLASH_OPUS56_V29_VERDICT.md` (7-gate audit table + PR #104 readiness checklist + `VERDICT: PASS` or exact blocker).
