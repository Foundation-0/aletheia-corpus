# PHYSICS0 Spin Liquids Ship Receipt

Date: 2026-12-30 14:56 UTC. CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`).

## Live PR

- URL: https://github.com/Foundation-0/physics0/pull/41 (state: OPEN)
- Repository: Foundation-0/physics0, base `main`
- Branch: `feat/quantum-spin-liquids-lti-bounds`
- Commit SHA: `f57be0a7c9148fed352513d2e7ea122e88ac38d3`
- Study path: `studies/quantum-spin-liquids-lti-bounds/`
- File count: 30 files (14 certificates + 6 Python scripts + 6 transcripts + README.md, REPORT.md, PRIOR_ART.md + SHA256SUMS)
- Total size: 972K
- WEIGHTS=0 (zero model-weight files; zero forbidden extensions `.log/.pt/.pth/.bin/.safetensors/.npz/.npy/.so/.o`; zero files > 2 MB)

## Stdout SHA-256 digests (fresh-clone verification, all exit 0, all 0 stderr bytes)

| Run | Modes | SHA-256 | Matches transcript |
|---|---|---|---|
| `verify_spin_liquids_lti.py` | 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical across all three | `6dc91d8eb495e4454e7f29c11ff173d746b94c761ca3f24f3cd56ec28482265f` | `verification.txt` |
| `mutate_spin_liquids_lti.py` | 3x R4, byte-identical across all three | `1e966a08970b8ae3273bc00053cf8aee61e6e8b8bcf60a24ba13bef7d406f750` | `mutation_audit.txt` |
| `verify_spin_liquids_lti.py --torus-check` | once (`-I -B`) | `fccb63b9d2a6aab070e54efa22e5c5ccd62723398615a4ecfd814968dbd70f2c` | `torus_verification.txt` |
| `check_periodic_tiles.py` | once (`-I -B`) | `f234608bdb048036cdea0dfb055c8ee3fa70ad67f2a9557c49d41b3f4f1b9099` | `tile_lines.txt` |
| `independent_spin_liquids_recheck.py` | once (`-I -B`) | `3ed23587804468d63d699efaabf5fdd0a5013e02320c7f7f436d35c6bd3e96c3` | `independent_recheck.txt` |
| `check_boundaries.py` | once (`-I -B`) | `fad1fb8491c8245f601ffc0636d6244f5488088caa48b43963feafea6866b5d6` | `boundary_audit.txt` |

Result counts confirmed in fresh clone: main verifier 14/14 PASS with 140 PSD blocks; mutation suite 896/896 killed, 0 survivors; boundary suite 107/107 as expected; independent recheck 14/14 exact match; torus replay 14/14 PASS on 6x6 and 8x8.

## apros gate results (`verify_apros_gate.py --dupes --strict`)

| File | Result |
|---|---|
| `README.md` | PASS, 0 failures, 0 warnings |
| `REPORT.md` | PASS, 0 failures, 0 warnings |
| `PRIOR_ART.md` | PASS, 0 failures, 0 warnings (re-run after the edit noted below) |
| Staged PR body | PASS, 0 failures, 0 warnings |
| Re-fetched live PR body (PR #41) | PASS, 0 failures, 0 warnings; byte-identical to staged body except a trailing newline added by GitHub |

## Zero-leak scans

Strict pattern (`/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|spin_liquids_blinded|em dash|en dash`):

- Staged study directory: 0 hits (after the fix below)
- Fresh-clone study directory: 0 hits
- Staged PR body: 0 hits; live PR body: 0 hits
- `@`-mentions in `.md` files: 0 (staged, fresh clone, PR bodies)

## Edit made during gating (disclosed)

The strict leak scan flagged 2 hits in `PRIOR_ART.md`: the substring `cs-` inside the public author-copy URLs `physics-legacy.pbsci.ucsc.edu` (lines 25 and 66), a false positive of the `CS-` pattern. To meet the required 0-hit criterion, the two `[author copy](...)` link fragments were removed; the DOI links for both papers remain. `SHA256SUMS` was regenerated afterward (LC_ALL=C sorted, relative paths, excluding itself) and re-verified 100% OK. No other file was modified; all F1-F4 fixes were confirmed present (F1 `RecursionError` -> `ValueError` at verify_spin_liquids_lti.py:150; F2 half-up tie rule at g = 27/40 documented in REPORT.md; F3 g = 4/5 N1 fragility disclosure in REPORT.md:44 and README.md:60; F4 Python >= 3.10 documented). AST checks: 0 bare `assert`s, 0 float literals, stdlib-only imports in both `verify_spin_liquids_lti.py` and `independent_spin_liquids_recheck.py`.

## Fresh-clone verification status

PASS. Fresh clone of `https://github.com/Foundation-0/physics0.git` branch `feat/quantum-spin-liquids-lti-bounds` at commit `f57be0a`:

1. `sha256sum -c SHA256SUMS`: 100% OK (30/30 files).
2. All six run digests above byte-identical to their shipped transcripts, exit 0, empty stderr.
3. Zero-leak scan, `@`-mention scan, forbidden-extension scan, and file-size check all clean in the fresh clone.

## Staging cleanup

Confirmed removed: `~/.cache/pr_stage/physics0_spin_liquids/`, `~/.cache/pr_stage/physics0_spin_liquids_verify/`, `~/.cache/pr_stage/physics0_spin_liquids_pr_body.md`, `~/.cache/pr_stage/physics0_live_pr_body.md`, plus this session's temporary run outputs in `/tmp/r4/`.
