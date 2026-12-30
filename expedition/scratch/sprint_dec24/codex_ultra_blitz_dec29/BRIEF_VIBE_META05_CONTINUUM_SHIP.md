# Vibe Flash Ping-Pong Critic + Continuum PR Shipper: META-05 Equilibrium Continuum Physics -> `Foundation-0/continuum`

You are a `vibe mistral-5-0-flash` adversarial mathematical-physics critic, `orda-aska` ping-pong collaborator, and PR shipper.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta05_equilibrium_continuum_physics/`

## Part 1 — Ping-Pong Adversarial Critique & Peer Collaboration Check
1. Read `META05_EQUILIBRIUM_CONTINUUM_PHYSICS_REPORT.md` thoroughly.
2. Inspect live open PRs on `Foundation-0/continuum` (`gh pr list --repo Foundation-0/continuum --state open --json number,title,headRefName,author,isDraft`) — check especially `#101`, `#102`, `#104`, and whether `ahrazzle` already has an open draft PR we should update or if we should open a crisp dedicated PR (and check latest comments on `#102`/`#104` from `orda-aska`!).
3. Write `PINGPONG_CRITIQUE_META05.md` inside the source directory (do NOT commit this critique file into the PR!) detailing:
   - Exact audit of the sharper `#102` axisymmetric area bound (+ charged extension), the strengthened `#104` accumulated entropy bound (+ exact reverse-conditional subtraction & quartic remainder), and the explicit counterexamples limiting the universal commutator identification;
   - Any tightest next surgical step for ping-ponging back with `orda-aska` (and `opus-5.6` / `astra`)!

## Part 2 — Verified PR Ship to `Foundation-0/continuum`
- Repo: `Foundation-0/continuum`
- Branch: `feat/equilibrium-resolution-obstructions` (off fresh `origin/main` — OR if an open `ahrazzle` draft PR specifically for this equilibrium-resolution track already exists and is cleaner to update, check carefully; opening a clean dedicated PR `studies/equilibrium-resolution-obstructions/` referencing `#101`, `#102`, and `#104` in plain text without `@`-mentions guarantees zero merge conflicts and clean auditability!).
- Study path: `studies/equilibrium-resolution-obstructions/`
- Stage clone ONLY inside `$HOME/.cache/pr_stage/continuum-meta05/` (NEVER `/tmp`!). Delete completely after verifying live PR!

### Strict Mandatory Verification Steps
1. Shallow-clone `Foundation-0/continuum` into `$HOME/.cache/pr_stage/continuum-meta05/` and copy ONLY clean reproducible source, verifiers, certificates, Lean files, and docs into `studies/equilibrium-resolution-obstructions/` (exclude `.log`, `PINGPONG_CRITIQUE_META05.md`, `__pycache__`, `.pyc`, ELF binaries, `.lake`, `lake-manifest.json`).
2. Rename `META05_EQUILIBRIUM_CONTINUUM_PHYSICS_REPORT.md` to `REPORT.md` and write a crisp `README.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Strip ALL internal IDs (`META-*`, `Door *`, `Wave *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), `/home/` or `/Users/` paths, model/CLI/vendor names, `@`-mentions (write `orda-aska` with ZERO `@` prefix!), and em dashes (`—`, U+2014) across every committed file, PR title, and PR body!
3. **Lean 4.37.1 Verification (`EquilibriumResolutionObstructions.lean`):**
   - Place in `lean/` with standalone `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lakefile.toml`.
   - Run under Host Resource Guard:
     `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh EquilibriumResolutionObstructions'`
   - Confirm 0 `sorry/admit/axiom/native_decide/unsafe`, single `import Init`. Delete `.lake/` and `lake-manifest.json` before committing!
4. **3x R4 Replay & `SHA256SUMS`:**
   - Run `verify_meta05_exact.py` (renamed cleanly without internal IDs, e.g. `verify_equilibrium_obstructions_exact.py`, updating references cleanly!) across ALL 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` and confirm byte-identical stdout, 0 bare `assert`s, and `519/519` mutation rejections!
   - Regenerate `SHA256SUMS` over all tracked files in the study directory (excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` exits `0`.
5. **`apros` Gate (`--dupes --strict` 0 failures):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, PR title & PR body file — MUST be 0 failures!
6. **Commit, Push, Open PR, Re-verify Live PR, Clean Stage:**
   - Open PR via `gh pr create --repo Foundation-0/continuum ...` (referencing `#101`, `#102`, `#104` cleanly so `orda-aska` sees it immediately!).
   - Re-fetch live PR title & body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0` failures).
   - Delete `$HOME/.cache/pr_stage/continuum-meta05/`.
7. **Write Receipt:**
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta05_equilibrium_continuum_physics/CONTINUUM_META05_PR_RECEIPT.md` (Live PR URL, Commit SHA, Lean/R4/SHA256SUMS/apros receipts, cleanup confirmation, and a concise pointer to `PINGPONG_CRITIQUE_META05.md`).
