# Fast-Ship PR Task: `Foundation-0/math0` — Bare-Operator Non-Normal Contraction Ratchets, Unstable-Shear Feedback & Four-Family Transfer Boundaries (`openai/math` Dec 31 Study)

You are shipping a completed, independently audited and sealed 7-file study from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_ns_ratchet_unification/`
to a clean pull request on **`Foundation-0/math0`** under:
`studies/non-normal-contraction-ratchets-and-feedback-boundaries/`

## Files to Stage & Polish
Read `SHA256SUMS.txt` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_ns_ratchet_unification/` and stage ALL 7 sealed study deliverables (do NOT copy `BRIEF_*.md`, `refs/`, or temporary logs):
- The bare-operator spec (`NS_DEC31_BARE_OPERATOR_SPEC.md`)
- The primary report (`SWARM_NS_RATCHET_REPORT.md` -> rename cleanly to `NON_NORMAL_RATCHET_REPORT.md` so no internal `SWARM_` prefix leaks into public filenames!)
- The recursive Why-Peel (`SOP27_WHY_PEEL_NS_RATCHET.md` -> rename cleanly to `RECURSIVE_WHY_PEEL_RATCHET.md` so no internal `SOP27` ID leaks!)
- The independent audit (`NS_RATCHET_INDEPENDENT_AUDIT.md`)
- Both exact stdlib Python programs (the primary engine & `verify_ns_ratchet_independent.py`)
- Any sealed summary/receipt (if appropriate, fold key hashes & results into a crisp `README.md` instead of leaving internal swarm receipt jargon).
- Write a crisp, self-contained `README.md` in Raz's voice per `apros` skill (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!) covering:
  1. Exact scope & provenance (bare-operator finite-dimensional analysis motivated by the four December 31 `openai/math` manuscript families `388-391`, with explicit strict separation — no finite-to-PDE blowup claim, no formal Lean compilation claim, explicit `NO_FORCED_LINK` boundaries).
  2. Core exact theorems verified in pure integer/rational arithmetic:
     - **A. Non-normal contraction ratchet & alternating transport:** Shear gain iff `s^2 (r - t)^2 > (1 - r^2)(1 - t^2)`; exact viscosity maxima and both `RD` orders; normal `U` counterexample `[[2,1],[1,1]]` (squared length `41/16`); exact necessary & sufficient uniform-diagonal no-gain criteria across `496` frames (`80` one-pass norm, `248` two-pass norm, `456` two-pass spectral); alternating `U, U^{-T}` giving `R^T R = I` at `nu = 0` with spectral radius `||R||^2 > 1`; compensated register displacement `D^{-1} U^{-1} [D, U]`; physical pullback curl obstruction (`U^{-*} = Q_G => F = id` across `20,880` curl tests).
     - **B. Unstable-shear feedback & disturbance suppression:** Harmonic steering plus Schur stability `L < g < V`, strict DC improvement at `c = 0` iff `2L < g < V`, exact interval cancellation `gc = 1 - a` paired with unavoidable frequency-gain cost (quarter-frequency obstruction).
     - **C. Cross-family transfer boundaries:** Exact separation across scalar restoration, rotation, lattice observations / `p`-adic Hankel Smith splitting, and symplectic lifting (`48` distinct source labels checked at `49` locations).
  3. Exact reproduction commands (3-mode parity on both Python scripts + `sha256sum -c SHA256SUMS.txt`).
- Update any internal cross-references inside the staged `.md`/`.py` files if filenames were cleaned (`NON_NORMAL_RATCHET_REPORT.md`, `RECURSIVE_WHY_PEEL_RATCHET.md`), regenerate `SHA256SUMS.txt` over ALL staged files (excluding `SHA256SUMS.txt` itself), and confirm `sha256sum -c SHA256SUMS.txt` passes 100%!

## Mandatory Public Hygiene & `V0` Verification Gates (ZERO EXCEPTIONS)
1. **Clean workspace:** Create a fresh temporary clone of `Foundation-0/math0` under `/tmp/ship_math0_ns_ratchet/` (do NOT dirty any existing repo clone). Branch name: `studies/non-normal-contraction-ratchets-and-feedback-boundaries`.
2. **Hygiene scrub across EVERY staged file (`.md`, `.py`, PR title & body):**
   - ZERO `/home/` or username paths (`shahid`, `/Users/`, `expedition/scratch`).
   - ZERO internal campaign IDs (`LPI-*`, `SOP-*`, `SOP27`, `Track S*`, `EXP-Q*`, `Swarm #*`, `KG-*`, `CS-*`, `AUDIT-*`, `OPUS56*`).
   - ZERO model, vendor, or CLI names (`opus`, `claude`, `gpt`, `codex`, `astra`, `gemini`, `neon`, `mistral`, `vibe`, `devin`) — keep `openai/math` ONLY where strictly required as upstream repository provenance.
   - ZERO em dashes (`—`) or en dashes (`–`) in any `.md` prose you write or touch; British spelling where natural (`apros` style). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <all_staged_md_files>` (MUST pass `0/0`!).
   - Preserve 100% of mathematical equations, exact rational/integer numbers, and proofs verbatim!
3. **3-mode byte-identical Python verification (on BOTH staged scripts):**
   - Run `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on BOTH scripts: all 3 stdout SHA-256 hashes per script MUST match byte-for-byte, stderr MUST be `0 B`, `PYCACHE=0` (`find . -name __pycache__` empty).
4. **Commit, push & open PR on `Foundation-0/math0`:**
   - Commit cleanly on `studies/non-normal-contraction-ratchets-and-feedback-boundaries`.
   - Push to `origin` and open PR via `gh pr create -R Foundation-0/math0 ...` with an `apros`-checked PR body (`verify_apros_gate.py --dupes --strict` `0/0`).
5. **Write compact receipt (`<= 25L`)** to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM17_NS_RATCHET_PR_RECEIPT.md`
   listing PR URL, commit SHA, branch, both scripts' 3-mode stdout SHA-256s, `SHA256SUMS.txt` check, `apros` gate result, and `LEAKS=0` / `PYCACHE=0` confirmation. Clean up `/tmp/ship_math0_ns_ratchet/` at the end.
