# Upstream PR #2 (PI-Approved): `FloatingPragma/observer-patch-holography`

PI explicitly approved posting this upstream PR (2026-12-18).

Source verified work:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/verify_oph_physics.py`
- Shipped reference in `Foundation-0/continuum#86` (`eae934d1`)

Execute with extreme care for upstream repo conventions (`SOP-23` + `SOP-24` `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for PR body, README, and issue comment prose).
2. Inspect `FloatingPragma/observer-patch-holography` BEFORE editing:
   - Check `CONTRIBUTING.md`, `README.md`, `LICENSE`, directory layout, Lean toolchain/project structure (`A5OPH.lean`, `Z6Descent.lean`, etc.), Python test structure, and `.github/workflows/*`.
   - Read issue `#1078` (`gh issue view 1078 -R FloatingPragma/observer-patch-holography --comments`) AND check open/recent PRs (`gh pr list -R FloatingPragma/observer-patch-holography --state all --limit 25`) to ensure ZERO overlap and that our contribution directly answers `#1078` and complements `A5OPH.lean:936` & `Z6Descent.lean:79` cleanly!
3. Fork `FloatingPragma/observer-patch-holography` to `ahrazzle/observer-patch-holography` (if not already forked) and clone cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_oph` (`git checkout -b feat/exact-jacobson-h4-z6-audit origin/main`).
   - Note: check if an earlier clone exists in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/` to inspect pinned `FEDERATION_LEVEL{0,1,2}.npz` paths inside the repo!
4. Prepare a clean, constructive, self-contained PR matching OPH's conventions:
   - Add a dedicated verification/audit module (following OPH's existing directory structure for proofs/scripts/tests) containing:
     * **Exact Finite Jacobson Audit (for `#1078`):** exact verification script checking OPH's pinned `FEDERATION_LEVEL{0,1,2}.npz` directly via relative repo paths, proving the exact law $\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$ (stationary iff $\mathrm{d}\langle C\rangle = 0$), explicit fixed-volume witness $\mathrm{d}(S+K)[e_{0111} - e_{1111}] = \ln 5 \neq 0$, microcanonical partition $Z = 775{,}200$, and clarifying how $w=-1$ arises in the continuum limit rather than finite federation microstates.
     * **Exact 600-cell / $H_4$ $B_6 = B_8 = B_{10} = 0$ Cancellation:** exact $\mathbb{Q}(\sqrt{5})$ weights (`25:32` port:seam, `25:27` McLaren port:face, `625:512:243` all-orbits weighted 11-design) showing how the 600-cell projected stencil cancels $B_6$ identically.
     * **Algebraic Complement to `A5OPH.lean` & `Z6Descent.lean`:** exact finite dimension check (`SimpleDims = [3,8,10]`, unique pair `(3,8)` at dim 11, no pair/triple at dim 12) + explicit Brauer commutator $\kappa = (1, -1_2, 1)$ check showing $\kappa \notin \Gamma$ for all $\Gamma \le \mathbb{Z}_6$ so $2.A_5$ embeds in all four quotients $G_\Gamma$ (explaining the `"passed": false` at `Z6Descent.lean:79`).
     * Include a clean pure-`Init` (or OPH-toolchain-matching!) Lean 4 certificate if OPH has a Lean directory — compile and `leanchecker --fresh` verify it against the exact OPH Lean toolchain (or standalone pure-`Init` Lean 4 matching OPH's `lean-toolchain`)! Do NOT break any existing OPH Lean files or CI workflows!
   - Verify 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) on the Python verifier running directly against OPH's real in-repo `FEDERATION_LEVEL{0,1,2}.npz` (all 106/106 or full suite PASS!), 0 bare asserts, 0 `__pycache__`.
   - Verify any existing OPH tests/linters relevant to touched files still pass!
5. Run strict hygiene leak scan:
   - `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' <added_files>` -> 0 hits!
   - Tone check: constructive, collegial, mathematically exact, Raz's `apros` voice (zero condescension, zero hype, clear attribution to OPH's existing files `A5OPH.lean` and `Z6Descent.lean`).
6. Commit cleanly, push branch `feat/exact-jacobson-h4-z6-audit` to `ahrazzle/observer-patch-holography`, open upstream PR on `FloatingPragma/observer-patch-holography` via `gh pr create --repo FloatingPragma/observer-patch-holography --head ahrazzle:feat/exact-jacobson-h4-z6-audit --base main` (referencing `Addresses #1078` / `Relates to #1078` accurately without auto-closing if `#1078` is broader!).
   - Also post a concise, helpful `apros` comment on issue `#1078` summarizing the exact finite identity $\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$ and linking the new PR.
7. Remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_oph` after confirming PR & comment URLs.
8. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_OPH_RECEIPT.md` with PR URL, `#1078` comment URL, commit SHA, Python 3x R4 SHA-256 + gate count, Lean verification result, leak scan=0, cleanup=YES.
