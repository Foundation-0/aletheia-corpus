# Blinded 7-Gate Independent Audit: FMM Integrality Rigidity (`Init`-only Lean 4.37.1)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Scope & Time Discipline
- Finish within `<= 15` minutes total. Do not invent extra side projects or redundant per-module `leanchecker` loops.
- Target workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/`
- Source build tree: `work/` (`work/assemble.sh`, `work/pkg/`, `work/docs/`, `work/upstream/`).
- Deliverable target: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/deliverable/`

## Step 0: Assemble Deliverable (if not already assembled)
- Run `bash [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/work/assemble.sh` so `deliverable/` and `deliverable/SHA256SUMS` are freshly generated from `work/`.
- Verify `cd deliverable && sha256sum -c SHA256SUMS`.

## 7 Mandatory Independent Gates (run inside an isolated copy under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/fmm_rigidity_lean_audit/`, then clean up with `chmod -R u+w ... && rm -rf ...`)
1. **Gate 1 — Checksum & Clean Tree Integrity:**
   - Copy `deliverable/` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/fmm_rigidity_lean_audit/pkg/` (excluding any `.lake/`).
   - Verify `sha256sum -c SHA256SUMS` passes 100%, zero `__pycache__`, zero `.lake/` inside `deliverable/`, zero stray temp files.
   - Verify `lean-toolchain` is Lean 4.37.1 and `lakefile.toml` / `lake-manifest.json` declare ZERO external dependencies (`Init`-only; no Mathlib, no Batteries, no Std outside Lean core).

2. **Gate 2 — Clean `lake build --wfail` + `leanchecker --fresh` (under Lean admission pool):**
   - Run ONE clean build and ONE fresh kernel check on the transitive root (`FmmRigidity` and `AxiomAudit`) wrapped in `host_resource_guard.py`:
     ```bash
     python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
       --exec --pool lean --pool-wait 1200 --min-mem-gib 4 --timeout-seconds 900 -- \
       bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/fmm_rigidity_lean_audit/pkg && lake build --wfail && "$HOME/.local/bin/leanchecker" --fresh FmmRigidity && "$HOME/.local/bin/leanchecker" --fresh AxiomAudit'
     ```
   - Record exact exit codes, build time, and declarations checked.

3. **Gate 3 — Axiom & Trust Boundary Audit (`0` sorryAx, `0` Classical.choice, `0` ofReduceBool):**
   - Run `lake env lean AxiomAudit.lean` (inside the snap dir) AND run an independent grep across all `*.lean` files for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Classical.choice`, `extern`.
   - Confirm every main theorem depends ONLY on `[]`, `[propext]`, or `[propext, Quot.sound]` (ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `ofReduceBool`, ZERO custom axioms).

4. **Gate 4 — Adversarial Statement Non-Vacuity & Mathematical Soundness Audit:**
   - Read the exact definitions and theorem statements in `FmmRigidity.lean` and `FmmRigidity/*.lean` (especially `Brent`, `Gauge`, `Bipartite`, `Q444`, `Unimodular444`, `Q336`).
   - Independently verify (both by reading the Lean definitions AND by cross-checking the encoded Q444 48-term formula and Q336 formula against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity/` or an independent Python exact-rational check):
     (a) Do `q444_satisfies_brent` and `q336_satisfies_brent` encode the genuine `<4,4,4>` (64-dim) and `<3,3,6>` (54-dim) matrix-multiplication Brent equations with NO trivialized/empty indices or vacuous `List.getD` zero-padding tricks?
     (b) Does `q444_integrality_rigidity_32` / `q444_integrality_rigidity_32_factors` genuinely prove that under ANY invertible `GL_4(Q) x GL_4(Q) x GL_4(Q)` sandwich gauge transformation (not restricted to diagonal or unimodular!), at most 32 of the 48 rank-1 terms can simultaneously be integral?
     (c) Does `q444_rigidity_at_32` / `q444_equality_unimodular` genuinely prove that achieving 32 integral terms forces the unimodular normalizer?
     (d) Does `q336_no_integral_term` genuinely prove 0 of the 40 terms can be made integral under any invertible gauge?
     (e) Check `List.getD` usages in `FmmRigidity/*.lean` — confirm bounds are never silently violated or exploited vacuously.
   - Report any subtle caveat, edge condition, or assumption honestly (Law 4).

5. **Gate 5 — `apros` Writing & Prose Gate:**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/deliverable/README.md [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/deliverable/PR_BODY.md`
   - Record exact failures/warnings. Note that `deliverable/` must NOT be mutated silently during audit; report exact issues if any exist so a follow-up step can polish them cleanly.

6. **Gate 6 — Hygiene, Licensing & Zero-Leak Scan:**
   - Check all files in `deliverable/` for zero `/home/`, zero internal IDs (`LPI-`, `SOP-`, `AUDIT-`, `Track S`, `EXP-Q`, `KG-`, `CS-`), zero secrets, zero model/vendor/CLI names, and confirm upstream license (`LICENSE.mat_mul`) matches attribution in `README.md`.
   - Also check whether `Foundation-0/math0` PR `#438` (`studies/fmm-integrality-rigidity/`) already has a directory structure this Lean package cleanly integrates with (check via `gh pr view 438 -R Foundation-0/math0 --json files,state,headRefName` — read-only, do NOT push or modify git!).

7. **Gate 7 — Final Verdict & Cleanup:**
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/fmm_rigidity_lean_audit/` completely (`chmod -R u+w ... && rm -rf ...`).
   - Write concise blinded audit report (`<= 70` lines, ZERO model/vendor/tier/CLI names) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_rigidity_lean/BLINDED_AUDIT_PLAY2_FMM_LEAN.md`
   - Must start with clear verdict: `VERDICT: PASS`, `VERDICT: PASS_WITH_CAVEATS`, or `VERDICT: FAIL`, followed by a compact table of Gates 1–7, exact theorem/declaration/axiom counts, `SHA256SUMS` count, and exact list of any minor doc/apros fixes needed before shipping to `Foundation-0/math0`.
