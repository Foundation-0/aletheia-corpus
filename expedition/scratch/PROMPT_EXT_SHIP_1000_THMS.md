Publish our 4 independently audited, PUBLIC_RELEASE_READY pure-mathematics Lean 4.36.0 theorem packages (1,000 pure-Init theorems total, ALL strictly <= [propext, Quot.sound], 100% mutation-killed, zero ML/RL/inference) into their public originating repositories under `Foundation-0` and attach immutable preservation anchors to every originating commit.

HARD RULES:
- Verify `isPrivate == false` via `gh repo view <repo> --json isPrivate` BEFORE touching or pushing to ANY repo!
- ZERO internal tracking IDs (`Track S*`, `S243..S250`, `STRIKE-*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), ZERO raw home paths (`[REDACTED_SECRET:unix_home_path]`), ZERO `.lake/`, ZERO `__pycache__/`, ZERO secrets.
- Check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` before touching any workflow file.
- Use clean temporary clones under `$HOME/.cache/ground0-ship/<repo-name>/` (delete when done).

THE 4 PACKAGES TO PUBLISH TO THEIR ORIGINATING PUBLIC REPOS:
1. `$HOME/Projects/expedition/track-s243-schur-steklov-pi-galois/` (230 pure-Init Lean 4.36.0 theorems: all-even-N Steklov-Schur Galois descent, N in {2,4,6,8,12}, 7-jet Picard ODE, odd-Basel pi^2/8 sandwich)
   -> Originating repo: **`Foundation-0/continuum`**, path `packages/schur-steklov-galois/`
   -> Preservation tag: `preserve/ground0/schur-steklov-galois`
   -> Topic in ground0: `03-steklov-schur-and-spectral-galois-descent`
2. `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/` (266 pure-Init Lean 4.36.0 theorems: exact algebraic Kahler-Schur-Plucker & PT-symmetric Krein-space invariants)
   -> Originating repo: **`Foundation-0/continuum`**, path `packages/kahler-schur-ptkrein/`
   -> Preservation tag: `preserve/ground0/kahler-schur-ptkrein`
   -> Topic in ground0: `04-kahler-geometry-bregman-and-pt-krein`
3. `$HOME/Projects/expedition/track-s247-strassen-spectrum-dsi-bath/` (292 pure-Init Lean 4.36.0 declarations: Strassen asymptotic spectrum exact certificates & discrete spectral-invariant open-system bath obstructions)
   -> Originating repo: **`Foundation-0/math0`**, path `packages/strassen-spectrum-dsi/`
   -> Preservation tag: `preserve/ground0/strassen-spectrum-dsi`
   -> Topic in ground0: `05-strassen-tensors-open-systems-and-lumpability`
4. `$HOME/Projects/expedition/track-s248-boltzmann-lumpability-metashield/` (212 pure-Init Lean 4.36.0 theorems: exact Boltzmann 2-block Markov lumpability, polymatroid fibring & formal axiom-firewall certificates)
   -> Originating repo: **`Foundation-0/formal-claims-audit`**, path `packages/boltzmann-lumpability-metashield/`
   -> Preservation tag: `preserve/ground0/boltzmann-lumpability-metashield`
   -> Topic in ground0: `05-strassen-tensors-open-systems-and-lumpability`

STEPS FOR EACH PACKAGE:
1. Copy clean source files ONLY (exclude `.lake/`, `__pycache__/`, `.git/`, temp files) into the target `packages/<pkg>/` inside a clean clone of the originating repo (`git checkout main && git pull`).
2. Run a final hygiene + build gate inside the cloned repo package:
   - `lake build` (0 warnings) & live `VerifyAxioms.lean` RC=0 (<= `[propext, Quot.sound]`), then remove `.lake/` before committing!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <pkg_dir> --safety-scan --include-host-hygiene` -> 0 findings!
   - Update the originating repo's root `README.md` with a concise table/entry linking the new verified package cleanly.
3. Make ONE clean dedicated commit per package (so each discovery has its OWN exact originating commit SHA & UTC timestamp!), push to `main` (verify `gh auth status` is `ahrazzle` first; if branch protection requires a PR, create & merge the PR cleanly and record the exact merged commit SHA on `main`!).
4. IMMEDIATELY attach **Preservation Anchors** to each pushed commit SHA:
   - Create annotated Git tag:
     `git tag -a preserve/ground0/<slug> <COMMIT_SHA> -m "PRESERVATION-CRITICAL: Provenance anchor cited by Foundation-0/ground0 (<topic>). DO NOT DELETE OR FORCE-REWRITE."`
     and `git push origin preserve/ground0/<slug>`.
   - Ensure label `preservation-critical` (`color: B60205`, description: `Preservation-critical provenance anchor cited by Foundation-0/ground0 — do not rewrite or prune`) exists on the originating repo (`gh label create ... --force`).
   - Post a concise commit comment via `gh api repos/<owner>/<repo>/commits/<COMMIT_SHA>/comments -f body="..."` marking the commit as a `PRESERVATION ANCHOR` referenced by `Foundation-0/ground0/<topic>/` (and append a concise Breakthrough Tracker update with label `preservation-critical` on the repo's open Breakthrough Tracker issue if one exists).
5. Record all 4 verified originating commits into `$HOME/Projects/expedition/scratch/GROUND0_WAVE33_ORIGIN_COMMITS.json` (with `origin_repo`, `package_path`, `slug`, `title`, `topic_folder`, `theorem_count`, `commit_sha`, `author_date_utc`, `committer_date_utc`, `commit_url`, `preservation_tag`, `preservation_tag_url`, `key_files`, `sha256_manifest`, `license`, `novelty_tier`, `oracle_type`, `summary`).
6. Clean up `$HOME/.cache/ground0-ship/` and write a <=12-line receipt to `$HOME/Projects/expedition/scratch/EXT_SHIP_1000_RECEIPT.md` (zero raw home paths).
