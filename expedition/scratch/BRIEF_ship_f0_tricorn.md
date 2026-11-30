# Shipper Brief: `ship-f0-tricorn` — Ship Verified `Foundation-0` Tri-Cornerstone PRs (`aletheia`, `continuum`, `cave-expedition`, `math0`)

## 0. Mandatory Profile & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`).
- **STRICTLY CPU-ONLY (ZERO GPU, ZERO ML/RL/weights/quantization).**
- **Standalone network commands (`SOP-20`):** Run `git push` and `gh` commands standalone (no `&&`/`;`/`||`/`$(...)` around pushes!).
- **Verify `isPrivate == false`** on EVERY target repo before cloning/pushing/commenting!
- **Check `gh api repos/Foundation-0/<repo>/code-scanning/default-setup --jq .state 2>/dev/null`** on EVERY repo — NEVER add duplicate `codeql.yml` when `"configured"`!
- **ZERO internal IDs** in ANY filename, code comment, commit message, PR title/body, or issue comment (`NO` `S236`, `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `R1..R6`, `#5xxx`, `unix_home_path`). Strip/rename any `s236` / `S236` module prefixes into clean permanent domain names appropriate to each repo (e.g., `ConstructiveGate`, `GaugeShadow`, `SchurOmitted`, `TuranTrace`, `CircCSS`, `HalfTie`)!
- Keep context `<300K` (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`). Stage all temporary clones under `$HOME/.cache/ship-f0-tricorn/<repo>/` and delete them after confirming ALL 4 PRs are OPEN, NON-DRAFT, MERGEABLE, and **100% CI + CodeQL GREEN**!

## 1. Source Artifact (R6 `PASS 0C/0H/0M`)
All verified Lean `4.36.0` pure-`Init` (`[Quot.sound, propext]`, 0 `Classical.choice`, 83 theorems, 0 warnings) & pure-$\mathbb{Q}$ Python code lives in `$HOME/Projects/expedition/track-s236-f0-tricorn/`.

## 2. Four Clean Upstream PRs (Inspect Each Repo's Existing Conventions & Open PRs First!)
For each of the 4 repos below, first run `gh pr list -R Foundation-0/<repo> --state open` and inspect the repo layout + CI workflows (`.github/workflows/`) so every PR integrates idiomatically with zero conflicts and passes EVERY workflow job (Python 3.11/3.12/3.13, Lean `4.36.0` `lake build`, CodeQL, `audit-check`) on the first push:

1. **PR 1 — `Foundation-0/aletheia` (The Method — Constructive Axiom Profile, NonVacuity, Self-Assumption & `comparator.json` Gate):**
   - Branch: `feat/constructive-nonvacuity-gate`
   - Integrate `aletheia_constructive_gate.py` (cleanly named/integrated per `aletheia` package layout, zero `s236` identifiers!) + full unit & R5 adversarial tests (`test_constructive_gate.py`), ensuring 100% compatibility with Python 3.11/3.12/3.13 and existing `aletheia` test suite (`pytest` / `unittest`).
2. **PR 2 — `Foundation-0/continuum` (The Roots — Exact Two-Loop Omitted-Variable Schur-Complement Inertia Defect & Orthogonal Gauge Invariance):**
   - Branch: `feat/schur-omitted-gauge-invariance`
   - Integrate `SchurOmitted.lean` + `GaugeShadow.lean` (pure-`Init` Lean `4.36.0`, `[Quot.sound, propext]`, 0 `Classical.choice`, clean namespace without `S236`) + exact-$\mathbb{Q}$ Python verifier + tests + `lake build` check matching `continuum`'s repo layout & CI!
3. **PR 3 — `Foundation-0/cave-expedition` (The Seed — Cave-Shadow Subspace Identifiability & Orthogonal Gauge Non-Identifiability Obstruction):**
   - Branch: `feat/cave-shadow-gauge-obstruction`
   - Integrate the Cave-Shadow Subspace Identifiability & Gauge Obstruction module (exact-$\mathbb{Q}$ oracle + independent cross-checker + `GaugeShadow.lean` pure-`Init` constructive certificate + R5 tests, clean naming, zero `s236` identifiers) matching `cave-expedition`'s layout & CI!
4. **PR 4 — `Foundation-0/math0` (Exact Spectral & Discrete Theorems — Turán Unitary Power-Sum Trace Ceiling, Block-Circulant $\mathbb{F}_2$ CSS Commutation `BB144`, and Exact Odd-$q$ Integer Half-Tie Characterization):**
   - Branch: `feat/turan-circcss-halftie-theorems`
   - Integrate `TuranTrace.lean`, `CircCSS.lean`, and `HalfTie.lean` (pure-`Init` Lean `4.36.0`, `[Quot.sound, propext]`, 0 `Classical.choice`, clean namespace matching `math0` Lean structure + exact-$\mathbb{Q}$/GF(2) Python verification test for `BB144` rank=66, k=12 and `q=3329, x=832` half-tie boundary)!

## 3. Quality, CI & Tracker Discipline
- On EVERY repo before committing:
  - Run repo's full local test suite + `lake build` (if Lean) + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-f0-tricorn/<repo>" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks, `0` `.pyc`, `0` internal IDs!).
  - Commit with `git commit -s` (DCO sign-off).
  - Push branch standalone and open a **NON-DRAFT** PR (`gh pr create`, NEVER `--draft`/`--admin`/`--force`).
- Wait for ALL GH Actions CI + CodeQL checks on ALL 4 PRs to pass **100% GREEN** (fix any CI failure cleanly!).
- Post a concise public Breakthrough Tracker update (`SOP-15`, `0` internal IDs, Law-4 tags) on the open tracker issue in each of the 4 repos (`gh issue list -R Foundation-0/<repo> --state open`).
- Clean up `$HOME/.cache/ship-f0-tricorn/`.

## 4. Handoff
Write `$HOME/Projects/expedition/scratch/PR_F0_TRICORN_RECEIPT.md` (`aletheia audit-check PASS`) with ALL 4 PR URLs, commit SHAs, CI check counts, and tracker comment URLs, then close with `post_message` (`<=8L / <=1,500 B` `[done]` + receipt path & SHA-256) + `swarm_wait` in the same final turn.
