# ASTRA-26 GPU Kernels PR Ship Receipt

Shipping run: CPU-only (`CUDA_VISIBLE_DEVICES=""` throughout; no GPU, no Lean).
Source (read-only, unmodified): `astra26_gpu_spinor_graph/` in this sprint directory.
Target: `Moissanite-Labs/kernels`, path `studies/complex-spinor-graph-memory-serving/`.

## Live PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/95
- Branch: `feat/complex-spinor-graph-memory-serving` (from `main`)
- Commit SHA: `a4918a3ff12f1be01c0f0e08b90433a188314cf8` (single commit, no vendor or co-author trailers)
- Title: "Complex spinor graph memory and graphed serving study at T = 8,192"
- Files in commit: 51 (50 sealed in SHA256SUMS plus SHA256SUMS itself)
- PR body ends with the exact line: `Posted via an automated research workflow on behalf of ahrazzle.` (verified as last content line of the live body)

## SHA256SUMS

- Entries: 50 files (all files in the study dir except SHA256SUMS itself).
- Staged bundle: `sha256sum -c SHA256SUMS` RC=0, all 50 OK. Re-verified after re-running run_r4.py, mutations.py and reduce.py (fixpoint): RC=0.
- Fresh clone of the pushed branch: `sha256sum -c SHA256SUMS` RC=0, all 50 OK, before and after running the full verification suite: RC=0.
- SHA256SUMS file digest: `d07616bbd7ddc9b8ca01177bf4fb4d5cece7c067eb5345e7008214cf8023041a`.

## 3x R4 parity (-I -B, -I -O -B, -I -B -W error), RC=0, byte-identical stdout

| Script | Staged stdout SHA-256 (all 3 runs) | Fresh-clone stdout SHA-256 (all 3 runs) |
| --- | --- | --- |
| verify_audit.py | `ef76a2999c21c6416ba17064d500b376ea06eb869e13dda8a6418366c5232715` | `ef76a2999c21c6416ba17064d500b376ea06eb869e13dda8a6418366c5232715` |
| mutations.py | `dfd4f7d63546aa0ef49f2cc6cf3cc0fd97ea92cfd11d9386d1bcf571a46486fb` | `dfd4f7d63546aa0ef49f2cc6cf3cc0fd97ea92cfd11d9386d1bcf571a46486fb` |

Staged and fresh-clone digests are identical. r4/ ships isolated/optimized/warnings.stdout for verify_audit.py plus mutations_isolated/optimized/warnings.stdout for mutations.py; R4.json records all six runs.

## Mutation suite

- 648 killed, 0 survivors (gate: >=250 kills, 0 survivors), staged and fresh clone, byte-identical MUTATIONS.json reproduction.
- Families: csv 399, verdict 91, source 48, gate_decision 41, graph_replay 18, pooled 18, wiki_replay 9, plan 8, hash 4, prefix 3, report 3, corpus 2, seals 2, worker 2.

## Audit result (staged and fresh clone, RC=0)

`verify_audit.py` PASS: gates G1 true, G2 false (honest fail), G3 true, G4 true, G5 true; G6 = the audit itself (3x R4 byte-identical, 0 survivors, SHA256SUMS verified). Table counts: TRAIN 27, DECODE 54, DECODE_POOLED 18, CAPACITY 3, PHASE 3, WIKITEXT 3, RECALL 18, WORKERS 15. VERDICTS.json digest `c5d65f4c67471ac39a5322fe3ee2fea044e4ed84ba0d17c0e8eaad5d08a33d24`, MUTATIONS.json digest `65047d1b1dd66367cc28107d2a2aa2ec4080a828b1fd829a532ec58ed160291c`. `reduce.py` re-derives DECODE_POOLED.csv and VERDICTS.json byte-identically.

## Prose gate (verify_apros_gate.py --dupes --strict)

0 failures / 0 warnings on all four texts:

1. README.md (staged and fresh clone): PASS 0/0.
2. REPORT.md (staged and fresh clone): PASS 0/0.
3. Staged PR body: PASS 0/0.
4. Re-fetched live PR body (PR #95): PASS 0/0 (live body differs from staged only by a GitHub-added trailing newline).

## Leak hygiene

- Task rg pattern (`/home/|shahid|ASTRA-26|astra26|ASTRA-24|astra24|codex|claude|opus|vibe|mistral|gemini|LPI-|SOP-|CS-[0-9]`) over the whole study dir: 0 hits, staged and fresh clone.
- Additional sweeps: `ASTRA|astra`, `neon|Track S|AUDIT-`, @-mentions in .md/.json: 0 hits.
- Fresh clone `git grep '/home/'` over the study dir: 0 hits.
- AST scan: 0 bare asserts across all 24 shipped .py files (staged and fresh clone).
- No `__pycache__` or .pyc in the commit; no binary weights (WEIGHTS=0); raw/, logs, zips, guard/queue/cpu/package scripts, BRIEF files and RECEIPTS.sha256 excluded.
- Preregistration scrub: exactly 4 identifier replacements (study name, two prior-study references, one earlier-study reference); no metric, seed, gate or threshold changed (verified by line diff). Original seal `4007f69e900442d8205da7830269fa98d329ca93982988c396d975407031280e` preserved alongside public-release pin `9a9b34e8ed36692acc2a737cfc7de5dede566e7f6ac503bff197c53a0c2a5245` in REPORT.md and verify_audit.py; PREREGISTRATION.sha256 carries the public-release pin.

## Adaptation record (documented in REPORT.md)

verify_audit.py, replay.py, mutations.py, run_r4.py, reduce.py and write_report.py were adapted for self-contained CPU verification without raw/, weights/ or RECEIPTS.sha256: all gates G1-G6, paired-seed calculations and pooled ratios are re-derived from the shipped CSVs; the detector provenance, Wiki trigger counts/overrides and typed graph retrieval (confusion matrix, precision/recall, scrambled-edge null, independent graph targets, C+G route bounds) are replayed on CPU from detectors.json, WIKI_CLASSES.npz and the deterministic stimulus generators against the recorded tables. No gate, threshold, seed or metric was weakened; raw-only evidence (raw logit digests, telemetry authentication, dense predictions, phase rollouts) is listed as recorded evidence in REPORT.md.

## Cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels_spinor_graph_serving/`: deleted (rm -rf) after push.
- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels_spinor_graph_verify/`: deleted (rm -rf) after fresh-clone verification.
- Auxiliary scratch (replay test dir, reference extracts, PR body drafts) also removed. Source directory left unmodified.
