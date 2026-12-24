# Finish Upstream PR #2 (PI-Approved): `FloatingPragma/observer-patch-holography`

**CRITICAL WARNING:** NEVER run `leanchecker --help` or `leanchecker --version`! `leanchecker` hangs waiting on stdin if passed `--help`! Always invoke it directly as `timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh <ModuleName>`!

ALREADY COMPLETED:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lean_draft/FiniteScreenAudit.lean` (5,924 B) ALREADY compiled cleanly under OPH's exact `v4.29.1` toolchain!
- Source verified Python oracle: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/verify_oph_physics.py` and `FINDINGS.md`.

Execute cleanly in <=15 turns:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lean_draft/FiniteScreenAudit.lean`.
2. Fork `FloatingPragma/observer-patch-holography` to `ahrazzle/observer-patch-holography` (`gh repo fork FloatingPragma/observer-patch-holography --clone=false` if not already forked), clone cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_oph` (`git checkout -b feat/exact-jacobson-h4-z6-audit origin/main`), and quickly inspect OPH's directory layout (`ls`, `CONTRIBUTING.md`, `A5OPH.lean`, `Z6Descent.lean`, where `FEDERATION_LEVEL*.npz` live, and `gh issue view 1078 -R FloatingPragma/observer-patch-holography`).
3. Place our clean, non-invasive audit artifacts inside OPH following its directory structure (do NOT break any existing OPH Lean/Python/CI files!):
   - Place `FiniteScreenAudit.lean` (pure `Init` matching OPH's `lean-toolchain` `v4.29.1`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) in an appropriate OPH subdirectory with its own clean `lakefile.toml` (or integrate into OPH's Lean project if clean & fast without breaking existing targets — verify `lake build` + `timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh FiniteScreenAudit` RC=0 + `#print axioms` standard only!).
   - Place the exact Python verifier (`verify_finite_screen_audit.py`, derived from `verify_oph_physics.py`, cleaned of all `/home/` paths and internal IDs, locating OPH's in-repo `FEDERATION_LEVEL{0,1,2}.npz` via `Path(__file__).resolve()` relative path) and run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) against OPH's actual in-repo `.npz` files -> assert identical stdout SHA-256, 0 bare asserts, 0 `__pycache__`.
   - Write a concise, collegial `README.md` in Raz's `apros` prose covering:
     * Finite Jacobson stationarity audit for `#1078` ($\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$, explicit witness $\mathrm{d}(S+K)[e_{0111}-e_{1111}] = \ln 5 \neq 0$, microcanonical $Z=775{,}200$, stationary iff $\mathrm{d}\langle C\rangle=0$, clarifying continuum limit for $w=-1$).
     * Exact 600-cell / $H_4$ $\mathbb{Q}(\sqrt{5})$ weights (`25:32`, `25:27`, `625:512:243` weighted 11-design) giving $B_6 = B_8 = B_{10} = 0$.
     * Algebraic complement to `A5OPH.lean` (`SimpleDims` dim-11 unique `(3,8)`, dim-12 no pair/triple) + Brauer commutator $\kappa = (1, -1_2, 1)$ analysis of `Z6Descent.lean:79` ($2.A_5$ embeds in all four $G_\Gamma$).
4. Leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia|swarm|kaizen' <added_dir>` -> 0 hits! Verify `git status` shows ONLY our clean added files (0 `.lake/`, 0 `__pycache__/`).
5. Commit, `git push -u origin feat/exact-jacobson-h4-z6-audit` (to `ahrazzle/observer-patch-holography`), open upstream PR via:
   `gh pr create --repo FloatingPragma/observer-patch-holography --head ahrazzle:feat/exact-jacobson-h4-z6-audit --base main ...`
   (use `Relates to #1078` — do NOT auto-close `#1078` — in collegial `apros` prose!).
6. Post a concise, constructive `apros` comment on `FloatingPragma/observer-patch-holography#1078` summarizing the exact finite law $\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$ and linking our PR.
7. Clean up `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_oph` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lean_draft`.
8. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_OPH_RECEIPT.md` with PR URL, `#1078` comment URL, commit SHA, Python 3x R4 SHA-256 + gate count, Lean `leanchecker --fresh` RC=0 + axioms, leak scan=0, cleanup=YES.
