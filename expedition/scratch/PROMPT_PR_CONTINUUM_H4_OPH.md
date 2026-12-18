# Task: Open Clean `apros` PR on `Foundation-0/continuum` for 600-Cell / $H_4$ $B_6$ Cancellation & OPH Exact Physics Audit (`vibe/mistral-5-0-flash`)

**MANDATORY FIRST STEP (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting ANY README or PR prose!

## Source Artifacts (Already Verified, 106/106 PASS, 3x R4 SHA `5d82dac0...`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/{FINDINGS.md, REPORT.md, verify_oph_physics.py}` (59.2 KB, 106/106 exact checks PASS: 600-cell/$H_4$ 120 icosians in $\mathbb{Z}[\phi]^4$ projected 3D stencil $B_6=B_8=B_{10}=0$; icosahedral $\mathbb{Q}(\sqrt{5})$ $C_4=-a^2/20$, $B_0=a^4/840$, $B_6=2a^4/7875$ vs $-a^4/12600$ ratio $-16/5$, exact cancellation at `25:32` / `25:27` McLaren / `625:512:243` weighted 11-design; finite Jacobson stationarity `#1078` exact witness $d(S+K)[e_i-e_j]=(C_i-C_j)\ln 5$ & microcanonical exact $Z=775200$; Brauer commutator $\kappa=(1,-1_2,1)$ showing $2.A_5$ embeds in all four $G_\Gamma=(SU(3)\times SU(2)\times U(1))/\Gamma$).

## Exact Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/continuum` (`git fetch origin`, inspect `git ls-tree origin/main` and open PRs `#83`–`#85` to match exact folder & naming style!).
2. Create an isolated git worktree off `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph` on branch `feat/h4-600cell-b6-cancellation-and-oph-audit`.
3. Stage a clean folder (e.g., `h4-600cell-isotropy-audit/`):
   - **Self-contained exact Python verifier** (adapted cleanly from `verify_oph_physics.py`): make sure EVERY test runs cleanly on a fresh checkout with ZERO hardcoded `[REDACTED_SECRET:unix_home_path]/...` paths! If any check reads `FEDERATION_LEVEL{0,1,2}.npz` from the external OPH clone, either construct the exact small icosahedral/subdivided carrier graphs directly in pure Python (or include a tiny `--oph-repo` optional flag while verifying the exact combinatorial graphs standalone with 100% deterministic exact arithmetic!) — confirm **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, RC=0, identical SHA-256, 0 bare asserts, 0 `__pycache__`)!
   - **Pure-`Init` Lean 4.36.0 Exact Algebraic Certificate (`H4IsotropyCert.lean` + `lakefile.toml` + `lean-toolchain`):** Fast 5-second pure-`Init` Lean 4 file certifying the exact rational identities:
     * `25 * (2 / 7875) + 32 * (-1 / 12600) = 0` (exact port:seam `25:32` $B_6$ cancellation cleared to exact integer arithmetic!),
     * McLaren `25:27` and all-orbits `625:512:243` weighted 11-design cancellation & normalization identities,
     * Exact finite Jacobson witness identity `(C_i - C_j) = 0 <-> d(S+K) = 0` on integer cut counts + deficit identity `A^2 = (6 - n5) * V`,
     * Dimension-exclusion arithmetic for compact simple Lie algebras of dim $\le 12$ (`3, 8, 10`: `11 = 3 + 8`, `12 = 3+3+3+3`, `12 = 1+3+8`!).
     Verify `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, `[propext, Classical.choice, Quot.sound]` only, `lake build` RC=0, `$HOME/.local/bin/leanchecker --fresh` RC=0 under `host_resource_guard.py --pool lean --min-mem-gib 8`!
   - Clean `apros`-voiced `README.md` (crediting Bernhard Mueller's `observer-patch-holography` cleanly & honestly, linking our exact findings, zero internal IDs `LPI-*`/`SOP-*`/`W2-*`/`CS-*`/`Track S*`/`EXP-*`, zero `[REDACTED_SECRET:unix_home_path]` paths!).
4. Verify INSIDE the worktree: 3x R4 parity, `lake build` + `leanchecker --fresh` RC=0, zero leaks/secrets/`.lake`/`__pycache__` in `git status`.
5. Commit cleanly, push `feat/h4-600cell-b6-cancellation-and-oph-audit` to `origin`, open a clean `apros`-voiced PR on `Foundation-0/continuum` via `gh pr create`, and remove the temporary worktree!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_CONTINUUM_H4_OPH_RECEIPT.md` (`<=25` lines) with PR URL, branch, commit SHA, all verification receipts, and clean-scan confirmation!
