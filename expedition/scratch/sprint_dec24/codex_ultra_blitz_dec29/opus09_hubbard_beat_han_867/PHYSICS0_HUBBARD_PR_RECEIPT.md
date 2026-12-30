# PHYSICS0 HUBBARD PR RECEIPT (OPUS-09c ship)

Date: 2026-12-29 (CST). Shipper: Mistral Vibe session running Mistral 5 Flash.

## PR

- URL: https://github.com/Foundation-0/physics0/pull/33 (OPEN)
- Title: Exact Lean-certified lower bound for the doped 2D Hubbard model (U=8, n=7/8): e >= -0.864008912617
- Branch: `feat/doped-2d-hubbard-u8-n78-exact-bound` (pushed to origin)
- Commit: `6b708ac5173b508921665cb25b9deaa5c5dec4d0` (61 files, study dir `studies/doped-2d-hubbard-u8-n78-exact-bound/`)
- Base: `main`. Links to #31 (-5521/6250 = -0.88336) in body text.

## Headline bound (as shipped)

e >= -4178090731359259806605745 / 4835703278458516698824704 = -0.864008912616969980... (denominator 2^82)
Improves on Han K = 7 (-0.867, arXiv:2006.06002) by +0.002991087383, with an exact, machine-checked certificate; improves on physics0#31 by +0.019351087383. No "world record" claim (Anderson-type ED bounds not exhaustively audited; Han's -0.77(3) is a K = infinity extrapolation, DMET -0.749(7)).

## SHA256SUMS

- 60 entries (all committed study files except SHA256SUMS itself), relative paths.
- `sha256sum -c SHA256SUMS`: 60/60 OK in the staging clone AND 60/60 OK in the independent fresh clone of the pushed branch.
- Certificate byte-identical to source: gz sha256 aa97271409177c22a568792f333e13ff6ed54a8837f3822946ec0876bb291a26; verifier sha256 b8651f94897990018c59e52c0b1cd2ad174d075738e860c3ee5b49daa08e5fa7 (both match the source report manifest).

## R4 exact Python parity (run in staged study dir, Python 3.14.8)

| mode | rc | stderr bytes | stdout sha256 | wall |
|---|---|---|---|---|
| `-I -B` | 0 | 0 | 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654 | 18s |
| `-I -O -B` | 0 | 0 | 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654 | 17s |
| `-I -B -W error` | 0 | 0 | 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654 | 17s |

- stdout byte-identical across all three runs; 63/63 mutations rejected; 4 corrupted inputs (Lunit factor entry +1, float, wrong density, missing file) all rejected rc=1 with 0-byte stderr.
- Fresh-clone 1x rerun (`-I -B`): rc=0, 0-byte stderr, stdout sha256 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654 (exact match).
- Clean `R4.txt` regenerated in the staging clone with relative paths only (the source R4.txt contained one /tmp path; not carried over).

## Lean 4.37.1 verification (serialized: flock on the shared lean.lock + systemd-run --user --scope MemoryMax=8G MemorySwapMax=0, LEAN_NUM_THREADS=4; from clean lean/ with no .lake)

| step | rc | wall |
|---|---|---|
| `lake build Hubbard` (empty build dir, 101 jobs) | 0 | 62s, 0 warnings |
| `lake env leanchecker --fresh Hubbard` | 0 | 148s (silent success, 0 bytes out/err) |
| `#print axioms` check | 0 | <1s |
| `lake env lean dev/Neg.lean` (negative controls) | 0 | 18s, 6/6 corrupted statements evaluate to false |

- Axioms on all six theorems (energy_exact, energy_ge_exact, energy_ge_decimal, energy_ge, energy_gt_han, Cert.run_sound): ONLY `propext, Classical.choice, Quot.sound`. No sorryAx, no Lean.ofReduceBool, no native_decide.
- `leanchecker --help` / `--version` were NEVER run (Lean 4.37.1 CLI crash constraint respected).
- Clean `lean_receipt.txt` regenerated in the staging clone (zero host paths); `lean/.lake/` and `lake-manifest.json` deleted before commit. git status showed zero .lake/ __pycache__/ .log/ .olean artifacts.

## apros gate scores (verify_apros_gate.py --dupes --strict)

| target | result |
|---|---|
| `studies/doped-2d-hubbard-u8-n78-exact-bound/README.md` | PASS, 0 failures, 0 warnings |
| staged PR body file | PASS, 0 failures, 0 warnings |
| LIVE PR body (re-fetched via `gh pr view 33 --json body`) | PASS, 0 failures, 0 warnings (byte-identical to staged except one trailing newline GitHub appends) |

- PR body ends with the exact footer: `Posted via an automated research workflow on behalf of ahrazzle.`
- Commit message contains no internal IDs and no vendor/tool names (the default co-author trailer was deliberately omitted per the ship brief's zero-vendor-names rule for commit messages).

## Forbidden-ID grep (mandated command)

`grep -rnE '/home/|OPUS-|ASTRA-|SOP-|LPI-|CS-|EXP-Q|claude|codex|mistral|gemini|anthropic|openai' studies/doped-2d-hubbard-u8-n78-exact-bound/`

- All TEXT files: 0 matches (verified with --exclude='*.gz', rc=1).
- KNOWN FALSE POSITIVE on the binary certificate: grep reports "binary file matches" for cert_main80.json.gz (rc=0, 0 stdout lines). Root cause: the 3 ASCII bytes `CS-` (43 53 2d) occur by chance at byte offset 130619 inside the deflate-compressed stream (surrounding bytes are high-entropy: 37 43 53 2d a4 03 dc 69). The DECOMPRESSED JSON scans completely clean. The gz was kept byte-identical on purpose: the verifier prints the gz sha256 into its stdout, so the mandated stdout sha256 2734cb4d... pins the gz bytes; recompressing would have broken the recorded certificate hash aa972714... and the required stdout hash. Flagging for the record; no content leak exists.

## Staging cleanup

- `$HOME/.cache/pr_stage/physics0_hubbard_u8_n78` (staging clone): DELETED after PR creation and live verification.
- `$HOME/.cache/pr_stage/physics0_hubbard_fresh` (fresh-clone verification): DELETED.
- Both deletions confirmed via filesystem check. (Run logs retained in `$HOME/.cache/pr_stage/logs/` outside the repo; other pre-existing pr_stage entries belong to other sessions and were left untouched.)
- Source artifacts under the OPUS-09 directory were READ-ONLY throughout; nothing there was modified except this receipt file.

## Fresh-clone verification summary

- Clone of branch `feat/doped-2d-hubbard-u8-n78-exact-bound` at commit 6b708ac5173b508921665cb25b9deaa5c5dec4d0 (matches pushed commit).
- `sha256sum -c SHA256SUMS`: 60/60 OK.
- 1x `python3 -I -B verify_hubbard_doped_beat_han.py`: rc=0, 0-byte stderr, stdout sha256 2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654, final line `PASS: energy per site of the 2D Hubbard model, t = 1, U = 8, n = 7/8: e >= -4178090731359259806605745/4835703278458516698824704 > -0.86401 > -0.867`.
- Live PR body gate: PASS 0/0.
