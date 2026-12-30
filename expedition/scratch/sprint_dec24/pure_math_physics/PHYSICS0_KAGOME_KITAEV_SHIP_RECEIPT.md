# PHYSICS0 Kagome-Kitaev Ship Receipt

Date: 2026-12-30 15:50 UTC. CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Live PR

- URL: https://github.com/Foundation-0/physics0/pull/42 (state: OPEN)
- Repository: Foundation-0/physics0, base `main`
- Branch: `feat/kagome-kitaev-lti-bounds`
- Commit SHA: `336f43c9bc2a1eacc088f972fabb529c7659eb6d`
- Study path: `studies/kagome-kitaev-lti-bounds/`
- File count: 39 files (20 certificates + 7 Python scripts + 8 transcripts + README.md, REPORT.md, PRIOR_ART.md + SHA256SUMS)
- Total size: 3.1M
- WEIGHTS=0 (zero model-weight files; zero forbidden extensions `.log/.pt/.pth/.bin/.safetensors/.npz/.npy/.so/.o`; zero files > 2 MB; zero `__pycache__`)

## Stdout SHA-256 digests (staging runs, all exit 0, all 0 stderr bytes)

| Run | Modes | SHA-256 | Matches transcript | Matches blinded-audit digest |
|---|---|---|---|---|
| `verify_kagome_kitaev_lti.py` | 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical | `9362d1ba2c37d69700a0398cab257e58d87b567e49a8dba1320dbab3765d0a55` | `verification.txt` | yes |
| `mutate_kagome_kitaev_lti.py` | 3x R4, byte-identical | `f3db4c68a9c6b9e5c94ef90be5c9c2e6bd45f15fb39f9d5cb1066ef1d27fd1dc` | `mutation_audit.txt` | yes |
| `check_boundaries.py` | 3x R4, byte-identical | `d41362e57df3bc551aee78ed87e7a02bd063047e0ff2d12b134551d572c609d7` | `boundary_audit.txt` | output byte-identical to audited log |
| `verify_kagome_kitaev_lti.py --torus-check` | once (`-I -B`) | `c3442615aeedf4a9abe79b13526e9bd48de1055e09bd626d1223bf511ca4f91b` | `torus_verification.txt` | yes |
| `check_periodic_tiles.py` | once (`-I -B`) | `23c04661b08d969940a8f2fb2de61dc8f1db16ce4eb09e9374f9a124ec9931ce` | `tile_lines.txt` | yes |
| `compare_bounds.py` | once (`-I -B`) | `a953b4ee673115454cbf4c5fc8190b281d7359399521113ca0b57444fbd57dd4` | `comparisons.txt` | yes |
| `independent_kagome_kitaev_recheck.py` | once (`-I -B`) | `e54884be3297f64f0233e913454bb1e590b0d1859b01c3ac12d53f4d0329a409` | `independent_recheck.txt` | yes (equals the audited 3x R4 digest) |

`parity.txt` records the nine per-mode 3x R4 lines (verify, mutate, boundaries x isolated/optimized/warnings), all `stderr=0` with byte-identical stdout per program.

Result counts confirmed: main verifier 20/20 PASS with 184 PSD blocks by exact Bareiss; mutation suite 2,096/2,096 killed, 0 survivors; boundary suite 34/34 mutants rejected with 3/3 controls passing (output byte-identical to the blinded-audit log); independent recheck 20/20 certificates, 184/184 PSD blocks all PSD, L <= U everywhere, Klein point L = U = -3/8 exact, pure Kitaev value inside [-0.1968246546939868, -0.1968246546939867]; torus replay 20/20 PASS on 6x6 and 8x8.

Novelty accounting confirmed: **11 N1, 9 N0, 0 N2**. Four Kagome N1 points (q = 1/10, 3/20, 1/5, 1/4) robust against any admissible nearest-neighbor shell-splitting anchor; q = -1/10, q = 1/20 and KH (1, -1) (margin 0.0005435094) hold on the current record and are flagged fragile in README.md, REPORT.md and PRIOR_ART.md. Exact Klein-dual control L = U = -3/8 (width 0) at (1, -2) disclosed. Honeycomb AFHM (1, 0) baseline -74897/128040 disclosed as an implied conversion of a published local operator, re-certified via Bareiss rank 924.

AST purity (staged tree): 0 bare `assert` statements across all 7 shipped `.py` files; 0 float literals and stdlib-only imports in `verify_kagome_kitaev_lti.py` and `independent_kagome_kitaev_recheck.py`. The optional generator `generate_kagome_kitaev.py` (NumPy/SciPy, 15 float literals) is disclosed as outside the trust base in README.md and REPORT.md, matching the sibling PR #41 convention.

## apros gate results (`verify_apros_gate.py --dupes --strict`)

| File | Result |
|---|---|
| `README.md` | PASS, 0 failures, 0 warnings |
| `REPORT.md` | PASS, 0 failures, 0 warnings |
| `PRIOR_ART.md` | PASS, 0 failures, 0 warnings |
| Staged PR body | PASS, 0 failures, 0 warnings |
| Re-fetched live PR body (PR #42) | PASS, 0 failures, 0 warnings; identical to staged body except a trailing newline added by GitHub |

## Zero-leak scans

Strict pattern (`/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|kagome_kitaev_blinded|CANDIDATE-KK`, case-insensitive) plus em/en dashes (U+2013/U+2014):

- Staged study directory (all 39 files): 0 hits
- Fresh-clone study directory: 0 hits
- Staged PR body: 0 hits; live PR body: 0 hits
- `@`-mentions in `.md` files: 0 (staged, fresh clone, PR bodies)
- Live PR body ends with the exact line `Posted via an automated research workflow on behalf of ahrazzle.`

Adaptations made during staging (disclosed): the verifier docstring internal project tag was replaced with a neutral description; `independent_kagome_kitaev_recheck.py` and `check_boundaries.py` were repointed from snapshot absolute paths to `Path(__file__).resolve().parent` relative paths (zero host paths, zero internal IDs). All transcripts were regenerated fresh from the staged directory; every digest reproduces the blinded-audit values byte-for-byte. Four duplicate URLs in PRIOR_ART.md were reduced to single occurrences to satisfy the `--dupes` gate (second mentions kept as plain text); over-long paragraphs were split at sentence boundaries to satisfy the 420-character paragraph rule; display-math blocks were kept free of internal blank lines.

## Fresh-clone verification status

PASS. Fresh clone of `https://github.com/Foundation-0/physics0.git` branch `feat/kagome-kitaev-lti-bounds` at commit `336f43c`:

1. `sha256sum -c SHA256SUMS`: 38/38 OK.
2. 3x R4 on `verify_kagome_kitaev_lti.py`, `mutate_kagome_kitaev_lti.py` and `check_boundaries.py`: all exit 0, 0 stderr bytes, byte-identical stdout across modes, each matching its shipped transcript (digests in the table above).
3. Single `-I -B` runs of `--torus-check`, `check_periodic_tiles.py` and `compare_bounds.py`: all match their shipped transcripts. The 4-minute independent recheck was not repeated in the fresh clone (verified in staging, digest `e54884be...` equals the audited 3x R4 digest).
4. Zero-leak scan, dash scan, forbidden-extension scan and file-size check all clean in the fresh clone.

## Staging cleanup

Confirmed. Both staging directories were deleted after verification:

- `$HOME/.cache/pr_stage/physics0_kagome_kitaev` (removed)
- `$HOME/.cache/pr_stage/physics0_kagome_kitaev_verify` (removed)

Temporary run directories used for transcript capture were also removed. Source directories under the sprint scratch area were never modified (read-only throughout).
