# Fast-Ship PR Task: `Foundation-0/math0` — Static Lean Audit & Exact Non-Normal Ratchet Thresholds for `openai/math` Unforced 3D Navier–Stokes (Commit `a2bbc6fd`)

You are shipping a completed, independently verified study from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/opus56_ns_audit/`
to a clean pull request on **`Foundation-0/math0`** under:
`studies/navier-stokes-lean-audit-and-ratchet-thresholds/`

## Files to Stage & Polish
Inspect all files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/opus56_ns_audit/`:
- `NS_LEAN_STATEMENT_AUDIT.md`
- `NS_FIVE_PAPER_SYNTHESIS.md`
- `SOP27_WHY_PEEL_NS_FAMILY388.md` -> rename cleanly to `RECURSIVE_WHY_PEEL_NS_FAMILY388.md` (NO `SOP27` internal ID in public filename or prose!)
- `verify_ns_ratchet_toy.py`
- `audit_ns_lean_static.py` (make sure it accepts a `--repo-root` CLI arg or defaults cleanly with ZERO hardcoded `/home/` user paths!)
- Add a crisp, self-contained `README.md` (in Raz's voice per `apros` skill — read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!) summarizing:
  1. Exact scope & provenance (`openai/math` PR #12, commit `a2bbc6fd`, CMI Fefferman reference PDF + errata, uncompiled static Lean audit vs kernel verification honestly demarcated).
  2. Statement audit verdict (`ComparatorChallenges/NavierStokes.lean`: 11 definitions + 4 theorems faithful, 0 loopholes; `4,425` files / `1,658,494` lines + `505` dependency-closure modules static-clean `0` `sorry`/`axiom`/`unsafe`/`implemented_by`/`native_decide`/`extern`; `1` stray `sorry` inside a definition at `ComparatorChallenges/NavierStokesVelocity.lean:454` outside the Clay file).
  3. Exact finite-dimensional non-normal ratchet theorems (`46,506` exact `int`/`Fraction` checks in `verify_ns_ratchet_toy.py`: `[D, U U^T] = 0 => ||R|| <= 1`, normal `U = [[2,1],[1,1]]` counterexample, exact closed-form shear & `SL_2` `sinh` amplification thresholds, and four source-checked premise corrections: Paper V not on Clay path, periodic `(B)`/`(D)` Lean-only, open ball in `H^3`/`L^infty`/`L^3` not `C_c^infty`).
  4. Exact reproduction commands (`python3 -I -B verify_ns_ratchet_toy.py`, `sha256sum -c SHA256SUMS.txt`).
- Generate `SHA256SUMS.txt` covering all study files (excluding `SHA256SUMS.txt` itself) and verify `sha256sum -c SHA256SUMS.txt`.

## Mandatory Public Hygiene & `V0` Verification Gates (ZERO EXCEPTIONS)
1. **Clean workspace:** Create a fresh temporary clone/worktree of `Foundation-0/math0` under `/tmp/ship_math0_ns_audit/` (do NOT dirty any existing repo clone). Branch name: `studies/navier-stokes-lean-audit-and-ratchet-thresholds`.
2. **Hygiene scrub across EVERY staged file (`.md`, `.py`, PR title & body):**
   - ZERO `/home/` or username paths (`shahid`, `/Users/`, `expedition/scratch`).
   - ZERO internal campaign IDs (`LPI-*`, `SOP-*`, `SOP27`, `Track S*`, `EXP-Q*`, `Swarm #*`, `KG-*`, `CS-*`, `AUDIT-*`, `OPUS56*`).
   - ZERO model, vendor, or CLI names (`opus`, `claude`, `gpt`, `codex`, `astra`, `gemini`, `neon`, `mistral`, `vibe`, `devin`).
   - ZERO em dashes (`—`) or en dashes (`–`) in prose you write/edit; British spelling where applicable (`apros` style). Run the repo's or plugin's `apros` gate:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <staged_md_files>` (MUST pass `0/0`!).
   - Preserve all mathematical formulas, exact counts, commit SHAs, and verbatim theorem statements with 100% fidelity!
3. **3-mode byte-identical Python verification (on staged `verify_ns_ratchet_toy.py` — and `audit_ns_lean_static.py --help` / syntax check):**
   - Run `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `verify_ns_ratchet_toy.py`: all 3 stdout SHA-256 hashes MUST match byte-for-byte, stderr MUST be `0 B`, `PYCACHE=0` (`find . -name __pycache__` empty).
   - Verify `audit_ns_lean_static.py` compiles cleanly under `python3 -I -B -W error -m py_compile` (with `PYTHONDONTWRITEBYTECODE=1` or removing any `__pycache__`!) and runs cleanly when pointed at `--repo-root [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/sparse_repo` (only as an invocation test; do NOT embed that path inside the script!).
4. **Commit, push & open PR on `Foundation-0/math0`:**
   - Commit cleanly on `studies/navier-stokes-lean-audit-and-ratchet-thresholds`.
   - Push to `origin` and open PR via `gh pr create -R Foundation-0/math0 ...` with a clean `apros`-checked PR body (run `verify_apros_gate.py --dupes --strict` on the PR body text file too!).
5. **Write compact receipt (`<= 25L`)** to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_NS_LEAN_AUDIT_PR_RECEIPT.md`
   listing PR URL, commit SHA, branch, 3-mode stdout SHA-256, `SHA256SUMS.txt` check, `apros` gate result, and `LEAKS=0` / `PYCACHE=0` confirmation. Clean up `/tmp/ship_math0_ns_audit/` at the end.
