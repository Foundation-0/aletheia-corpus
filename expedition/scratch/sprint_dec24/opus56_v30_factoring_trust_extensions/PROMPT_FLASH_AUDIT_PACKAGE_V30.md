You are performing the independent blinded 7-gate audit, final PR-ready packaging (**PR #105**, `Foundation-0/math0`: `studies/factoring-trust-coupled-and-bounded/`), and upstream PR triage (STRICTLY READ-ONLY / LOCAL PROPOSAL — DO NOT POST TO ANY 3RD-PARTY REPO!) for `OPUS56_V30` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions`

### Context
The prior run (`OPUS56_V30`, pure `claude-opus-5-6`) already completed:
- Full 8-module, 95-theorem `Init`-only Lean 4.37.1 library (`deliverable/lean/FactoringTrustExt/*.lean` + `PrintAxioms.lean`), compiled clean (`21 jobs`) and checked with `leanchecker --fresh` (exit 0).
- Zero-shared-code counterexample verifier (`deliverable/py/verify_counterexamples.py`) verified across all 3 Python flag modes.
- `deliverable/README.md` and `deliverable/SOP27_WHY_PEEL.md`.
It hit the 30-minute wall clock right while finishing `SHA256SUMS`, `apros` gate verification, `OPUS56_V30_REPORT.md`, and upstream PR triage.

### Your Tasks (Strict Hygiene & Independent Verification)
1. **Independent Clean-Room Lean Verification:**
   - Copy `deliverable/lean` WITHOUT `.lake/` to `/tmp/audit_v30_lean`.
   - Verify `lake-manifest.json` has `packages = []`, `lean-toolchain` is `leanprover/lean4:v4.37.1`, and ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib` anywhere in `*.lean`.
   - Run `lake build --wfail`, `lake env lean PrintAxioms.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh -v FactoringTrustExt`.
   - Confirm EVERY single theorem in `PrintAxioms.lean` depends ONLY on `[]` or a subset of `[propext, Classical.choice, Quot.sound]`.
   - Save clean logs into `deliverable/lean/` (`build.log`, `axioms.log`, `checker.log` — matching what `deliverable/README.md` references: "The three logs in `lean/` record these runs" — ensure ZERO `/home/` host paths appear inside those logs!).
2. **Independent Python Counterexample Verification:**
   - Check `deliverable/py/verify_counterexamples.py` has ZERO bare `assert` statements (use AST check!).
   - Run `verify_counterexamples.py` under all three flag modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout and exit code 0!
3. **Deliverable Hygiene & Packaging (`deliverable/` for PR #105):**
   - **CRITICAL:** Delete `deliverable/lean/.lake` and any `__pycache__` before hashing! Add `deliverable/.gitignore` ignoring `lean/.lake/` and `__pycache__/`.
   - Rename `deliverable/SOP27_WHY_PEEL.md` -> `deliverable/WHY_PEEL.md` (and copy the original to parent `SOP27_WHY_PEEL_OPUS56_V30.md`), updating the table reference in `deliverable/README.md` so ZERO internal `SOP27` / `SOP-*` IDs appear in `deliverable/` filenames or text!
   - Scan ALL files in `deliverable/` for internal IDs (`OPUS56`, `V30`, `V29`, `LPI-`, `SOP-`, `SOP27`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), `/home/<user>` paths, secrets, and agent/vendor names — fix any hits cleanly!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` AND on `deliverable/WHY_PEEL.md --dupes --strict` -> BOTH MUST pass `0/0`! (Tighten phrasing if needed while preserving exact math & voice.)
   - Generate `deliverable/SHA256SUMS` covering 100% of files in `deliverable/` and verify `(cd deliverable && sha256sum -c SHA256SUMS)` = 100% OK!
   - Clean up `/tmp/audit_v30_lean`.
4. **Upstream PR Triage for `Cyphrme/factoring-trust` (LOCAL ONLY — DO NOT POST!):**
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_EXCAVATE_FACTORING_TRUST_RECEIPT.md` and the findings in `deliverable/README.md` + `deliverable/WHY_PEEL.md` (e.g., `closure_gap`, `divergence_iff_forkStable` without transitivity, `coupled_obstruction`, `adjoint_asymmetry`).
   - Write a crisp local proposal file `UPSTREAM_PR_PROPOSALS.md` listing any genuine, high-value, non-intrusive upstream issues/PRs we could offer `Cyphrme/factoring-trust` (held strictly for Raz's `SOP-23` sign-off — ZERO GitHub API calls to `Cyphrme`!).
5. **Write Required Summary Files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/`:**
   - `OPUS56_V30_REPORT.md` (complete summary of all 8 Lean modules, 95 theorems, exact counterexamples, `SHA256SUMS` hash, and upstream triage summary).
   - `AUDIT_FLASH_OPUS56_V30_VERDICT.md` (7-gate audit table, PR #105 readiness checklist, and `VERDICT: PASS` or exact blocker).
