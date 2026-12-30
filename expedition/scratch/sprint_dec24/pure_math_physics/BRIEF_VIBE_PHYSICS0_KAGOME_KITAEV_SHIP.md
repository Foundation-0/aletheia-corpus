# Ship Audited 2D Kagome J1-J2 & Honeycomb Kitaev-Heisenberg LTI/SDP Bounds (`11x N1 / 9x N0`) to Foundation-0/physics0

You are packaging and opening a clean, `WEIGHTS=0`, self-verifying PR to `Foundation-0/physics0` under subdirectory `studies/kagome-kitaev-lti-bounds/` on branch `feat/kagome-kitaev-lti-bounds`.

## Source Directories (READ-ONLY — NEVER modify originals!)
1. Primary candidate artifacts (`20` exact-rational certificates, `PASS` under blinded audit with zero defects):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra39_kagome_kitaev_lti/`
2. Blinded independent audit artifacts (verdict: **clean `PASS`**, `0` soundness defects, `184/184` PSD blocks, `34/34` boundary mutants rejected):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kagome_kitaev_blinded_audit_r1/`
   - Include `independent_kagome_kitaev_recheck.py` and `check_boundaries.py` cleanly pointed at relative `Path(__file__).resolve().parent` (local study directory, ZERO `/home/` or snapshot paths, ZERO internal IDs!).

## Mandatory Skills to Read BEFORE Writing Public Prose (`README.md`, `REPORT.md`, `PRIOR_ART.md`, PR body)
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

## Staging & Packaging Requirements
1. Clone `https://github.com/Foundation-0/physics0.git` into `$HOME/.cache/pr_stage/physics0_kagome_kitaev/` (NEVER `/tmp`), branch `feat/kagome-kitaev-lti-bounds` from `origin/main`.
2. Copy into `studies/kagome-kitaev-lti-bounds/`:
   - All `20` exact-rational certificates (`kagome_*.json`, `kh_*.json`, matching exact directory layout expected by `verify_kagome_kitaev_lti.py`).
   - All clean pure-stdlib Python scripts from `astra39_kagome_kitaev_lti/`: `verify_kagome_kitaev_lti.py`, `mutate_kagome_kitaev_lti.py`, `check_periodic_tiles.py`, `compare_bounds.py`, and any generator script (exclude `*.log`, `BRIEF_*.md`, `__pycache__`, temp files).
   - `independent_kagome_kitaev_recheck.py` and `check_boundaries.py` from `kagome_kitaev_blinded_audit_r1/` adapted to local relative paths (`./`, zero host paths, zero internal IDs).
   - Regenerate fresh transcripts (`verification.txt`, `mutation_audit.txt`, `torus_verification.txt`, `tile_lines.txt`, `comparisons.txt`, `independent_recheck.txt`, `boundary_audit.txt`, `parity.txt`) from the staged study directory (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
3. **Verification (`3x R4` & AST Purity, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
   - Confirm AST purity (`0` float literals, `0` bare `assert`s, stdlib-only imports) in `verify_kagome_kitaev_lti.py` and `independent_kagome_kitaev_recheck.py` (and `0` bare `assert`s across all `.py` files!).
   - Run **3x R4** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) on `verify_kagome_kitaev_lti.py`, `mutate_kagome_kitaev_lti.py`, and `check_boundaries.py` (`34/34` mutants rejected + `3/3` controls pass), plus at least 1 clean run (`-I -B`, `0` stderr) of `independent_kagome_kitaev_recheck.py` (~4 min; confirm `20/20` PASS, `184/184` PSD blocks, `L <= U` everywhere — run once to stay well inside wall-clock budget, noting the audited 3x R4 digest `e54884be...`!), `--torus-check`, `check_periodic_tiles.py`, and `compare_bounds.py`!
4. **Prose, Honest Caveats, & `apros 0/0` Gate:**
   - Write crisp, honest, Raz-voiced `README.md`, `REPORT.md`, and `PRIOR_ART.md` (adapting `ASTRA39_KAGOME_KITAEV_REPORT.md` & `PRIOR_ART_KAGOME_KITAEV.md` cleanly with zero em/en dashes, zero internal IDs, zero host paths).
   - Reference prior `Foundation-0/physics0` PRs #40 and #41 naturally as sibling 2D frustrated quantum magnetism studies (completing the 5-lattice suite: Square $J_1$-$J_2$, Shastry-Sutherland, Triangular $J_1$-$J_2$, Kagome $J_1$-$J_2$, and Honeycomb Kitaev-Heisenberg).
   - Preserve exact audited novelty accounting (**`11 N1, 9 N0, 0 N2`**) and ALL honest disclosures:
     - Exact Klein-dual control `L = U = -3/8` (`width = 0`) at `(1, -2)`, and pure Kitaev `(0, +/-1)` checked against independently computed `[-0.1968246546939868, -0.1968246546939867]`.
     - Four Kagome `N1` points (`q = 1/10, 3/20, 1/5, 1/4`) are robust against any admissible nearest-neighbor shell-splitting anchor; `q = -1/10`, `q = 1/20`, and `KH (1, -1)` (`margin 0.0005435094`) hold on the current record but are explicitly flagged as fragile.
     - Honeycomb AFHM `(1, 0)` baseline `-74897/128040` is an implied conversion of a published local operator (re-certified via Bareiss rank `924`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, and the staged PR body — require **0 failures AND 0 warnings**!
   - Run strict zero-leak scan across ALL staged files (`0` `/home/`, `/Users/`, username; `0` internal IDs `ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|kagome_kitaev_blinded|CANDIDATE-KK`; `0` em/en dashes; `0` `@`-mentions in `.md`; `WEIGHTS=0`; `0` `__pycache__`).
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Seal, Push, Open PR, Fast Fresh-Clone Verify, Clean Up, & Write Receipt:**
   - Seal `SHA256SUMS` (`LC_ALL=C` sorted, relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` (`100% OK`).
   - Commit, push `feat/kagome-kitaev-lti-bounds`, and open PR via `gh pr create --repo Foundation-0/physics0 ...`.
   - Re-fetch the LIVE PR body via `gh pr view <num> --repo Foundation-0/physics0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` + zero-leak scan on the live body!
   - Run ONE fast fresh clone (`git clone --depth 1 --branch feat/kagome-kitaev-lti-bounds ...`) into `$HOME/.cache/pr_stage/physics0_kagome_kitaev_verify/`, run `sha256sum -c SHA256SUMS` + `3x R4` on `verify_kagome_kitaev_lti.py`, `mutate_kagome_kitaev_lti.py`, and `check_boundaries.py` + single-run check of `--torus-check`, `check_periodic_tiles.py`, `compare_bounds.py` (do NOT repeat the 4-min independent recheck in the fresh clone once verified in staging to keep turnaround fast!), confirm byte-identical digests, then **DELETE BOTH staging directories** (`rm -rf "$HOME/.cache/pr_stage/physics0_kagome_kitaev" "$HOME/.cache/pr_stage/physics0_kagome_kitaev_verify"`).
   - Write final concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_KAGOME_KITAEV_SHIP_RECEIPT.md`
     with exact PR URL, commit SHA, file count, total size, `3x R4` & independent recheck digests, `11 N1 / 9 N0` confirmation, `apros 0/0`, `0` leaks, fresh-clone confirmation, and staging cleanup confirmation.
