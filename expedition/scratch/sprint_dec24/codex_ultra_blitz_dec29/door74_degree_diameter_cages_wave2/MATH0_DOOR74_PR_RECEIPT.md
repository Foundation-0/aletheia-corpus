# PR Receipt: Cayley Degree-Diameter Interconnects & Girth-7 Cage Records (Wave 2)

## Live PR

- **URL:** https://github.com/Foundation-0/math0/pull/478
- **Branch:** `feat/cayley-degree-diameter-and-cages-wave2` (off fresh `origin/main` at `e416252`)
- **Commit SHA:** `2cdcd754510a5c5878a9212fe434c87440e8dbdf`
- **Target path:** `studies/cayley-degree-diameter-and-cages-wave2/`
- **Files changed:** 173 files, 19,849 insertions

## Lean 4.37.1 Verification

- **Toolchain:** `leanprover/lean4:v4.37.1` (pinned in `lean/lean-toolchain`)
- **Build:** `lake build` succeeded (5 jobs, 1.5s)
- **Checker:** `lake env leanchecker --fresh CayleySchreierInterconnects` exited 0 (quiet on success)
- **Guard:** Ran under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`
- **Imports:** Single `import Init` (line 1)
- **Forbidden constructs:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`
- **Cleanup:** `.lake/` and `lake-manifest.json` deleted before commit

## R4 Replay (3x Python modes)

- **Modes:** `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
- **Environment:** `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`
- **Result:** All 3 modes exited 0 with byte-identical stdout
- **SHA-256 of output:** `6fa3d8777b6e4e3a1998fa4a81d0f468f4a2191d0a8d3b645a9b4f2a699614f4` (matches `R4.txt`)
- **parity.sh:** exited 0, all 3 modes confirmed identical
- **Bare asserts:** 0 found across all `.py` files
- **Mutation rejection:** 244/244 (230 interconnect + 14 cage)
- **Comparisons verified:** 25 strict rows, 21 distinct witnesses

## SHA256SUMS

- **Entries:** 172 (all tracked files except `SHA256SUMS` itself)
- **Verification:** `sha256sum -c SHA256SUMS` exited 0, all entries OK

## apros Gate (SOP-24)

- **Script:** `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`
- **Local files:**
  - `README.md`: PASS (0 failures, 3 A8 warnings)
  - `REPORT.md`: PASS (0 failures, 13 A8 warnings) -- fixed 1 duplicate-URL A7 failure before commit
  - `pr_title.txt`: PASS (0 failures)
  - `pr_body.md`: PASS (0 failures, 1 A8 warning)
- **Live PR (re-fetched via `gh pr view`):**
  - Title: PASS (0 failures)
  - Body: PASS (0 failures, 1 A8 warning)
- **A8 warnings** are paragraph-length advisories, always warnings, never failures.

## Content Hygiene

- **Em dashes (U+2014):** 0 across all staged files
- **Internal IDs** (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `DOOR74`): 0
- **Host paths** (`/home/`, `/Users/`): 0
- **Vendor/model names** (codex, claude, gpt, mistral, vibe, etc.): 0
- **@-mentions:** 0
- **Excluded files:** `.log` files, `__pycache__`, `.pyc`, `.lake`, `lake-manifest.json` -- none present
- **Renamed:** `DOOR74_DEGREE_DIAMETER_CAGES_WAVE2_REPORT.md` -> `REPORT.md`
- **New files:** `README.md` (in Raz's voice per apros), `lean/lean-toolchain`, `lean/lakefile.toml`, `.gitignore`

## Stage Directory

- **Path:** `$HOME/.cache/pr_stage/math0-door74/`
- **Status:** Deleted completely after verifying live PR. Confirmed gone.
