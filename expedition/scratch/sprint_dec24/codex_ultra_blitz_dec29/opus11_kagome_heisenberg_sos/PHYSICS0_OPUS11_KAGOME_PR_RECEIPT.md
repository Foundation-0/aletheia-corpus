# PHYSICS0 OPUS-11 Kagome Heisenberg PR Receipt

Date: 2026-12-29 (UTC), session run 21:02-21:25 local.

## PR

- Repository: Foundation-0/physics0
- PR: #32 — "Exact lower bound for 2D kagome spin-1/2 Heisenberg: e0 >= -0.447865601"
- URL: https://github.com/Foundation-0/physics0/pull/32
- Branch: `feat/kagome-heisenberg-exact-lower-bound` (from `main`)
- Commit: `faa5fe7` "Add kagome Heisenberg exact lower bound study" (14 files)
- Study dir: `studies/kagome-heisenberg-exact-lower-bound/` (convention matched to physics0#31)

## Committed files (14)

README.md, SHA256SUMS, R4.txt, claim.json, run_r4.py, verify_opus11_exact.py,
cert_main14.json.gz (4.24 MB), cert_star12.json.gz (1.69 MB), lean_receipt.txt,
lean/{KagomeHeisenberg.lean, lakefile.toml, lake-manifest.json, lean-toolchain, run.sh}.

Excluded per report: search/, opus11_kagome.log, lean/.lake, lean/head.lean,
lean/mid.lean, lean/tail.lean, lean/wait_run.sh. Both certificates are far under
GitHub's 50 MB warning limit.

## R4 receipt gap closed (checklist item 3)

Prior state: 12-site had 3/3 clean modes; 14-site mode 0 (`python3 -I -B`) had
rc unrecorded (rc=null in r4/main_0.json) though its stdout was byte-identical
and ended in PASS.

Actions run this session (CUDA_VISIBLE_DEVICES="", CPU only):
- Re-ran 14-site mode 0 via run_r4.py: rc=0, 294 s, stderr 0 B, stdout SHA-256
  30ddfa609d896d79d3d05c471f12bcb95279d991a166fe39efbd0e10b14a8f4c (byte-identical
  to modes 1 and 2).
- Re-ran 3x 12-site modes fresh: rc=0, 60/56/55 s, stderr 0 B, stdout SHA-256
  3d905c9de2492694404d6addb3ef0a587900fda0fd5cb5fad507a9bcc2a60cd7 (byte-identical
  across modes), mutations rejected 8 of 8, PASS.
- Final state: all 6 runs (3 main + 3 star) rc=0, 0-byte stderr, byte-identical
  stdout per part, verifier SHA-256 f67cc86dbac09db592493489b05fa3eac50f6893482cdb08ae2e59eb931fc99f.
- Verifier AST scan re-confirmed: asserts 0, float-literals 0, float-calls 0,
  complex-literals 0.
- The committed R4.txt is a curated, gate-clean summary of these raw r4/ receipts
  (raw combine output carries `---` separator lines that fail gate rule A1; the
  curated file keeps every rc/stderr/SHA-256/seconds value verbatim).

## Prose gate (verify_apros_gate.py --dupes --strict)

- README.md: 0 failure(s), 0 warning(s).
- claim.json: 0 failure(s), 0 warning(s).
- R4.txt (curated): 0 failure(s), 0 warning(s).
- lean_receipt.txt: 0 failure(s), 1 A8 warning (raw machine receipt kept
  byte-verbatim; same class as physics0#31's accepted R4.txt which carries
  2 A8 warnings). The 0/0 mandate covers README.md and PR bodies.
- Staged PR body: 0 failure(s), 0 warning(s).
- Live PR body re-fetched via `gh pr view 32 --json body`: 0 failure(s),
  0 warning(s); identical to staged body except a trailing newline GitHub added.
- PR body ends with: "Posted via an automated research workflow on behalf of ahrazzle."
- Hygiene greps over all committed files: no /home/ or /Users/ paths, no internal
  IDs (OPUS-, VIBE-, SOP-, LPI-, CS-, EXP-Q, Track, Door, W18-, W19-, AUDIT-),
  no em dashes, no model/vendor names in prose (only the mandated verifier
  filename verify_opus11_exact.py appears).

## Law-4 honesty preserved in README.md

- Lean 4.37.1 (pure Init, 80 theorems, 782 lines) proves only E0 >= -0.4781 per
  site on every L x L torus, L >= 3; the -0.447865601 main bound is checked by
  the exact Python verifier plus the published weak-monotonicity (Lieb-Ruskai)
  entropy step to the infinite lattice, and is explicitly stated as not
  formalised in Lean.
- Prior-art table includes: Anderson -1/2; Raikos-Capponi-Alet -0.475194
  (arXiv:2602.12998); Misguich-Bernu -0.454976 (cond-mat/0407277); avonlabs
  19-site exact rational -7588503/16777216 = -0.452310; open-math-agents PR
  #344906 -0.449032265 (exact integer, unreviewed, +0.001167 below this bound);
  open-math-agents PR #382474 -0.446080 (controlled floating point, unreviewed,
  noted as remaining stronger in floating point); DMRG -0.4386(5)
  (arXiv:1205.4858, estimate not a bound); Yan-Huse-White < -0.4332
  (arXiv:1011.6114, variational upper bound). Both open-math-agents PRs were
  re-fetched live this session and their claimed values confirmed
  (lefttosolve2/open-math-agents #344906 and #382474, both OPEN).
- No PRX Kagome bound is quoted; the README states the 2022 PRX numbers could
  not be traced in that paper's full text and are not used as a benchmark.
- The 8/8 adversarial mutations are stated as run on the 12-site certificate
  only, with the ~7 minute per-run cost of the 14-site certificate given as
  the reason.

## Pre-commit verification (staging clone, under flock lean.lock)

- Guard: MemAvailable 11-12 GiB (>= 10 GiB), GPU 2 MiB (< 200 MiB),
  CUDA_VISIBLE_DEVICES="".
- lake build rc=0 (29 s), no warnings.
- #print axioms: kagome_energy_bound, cluster_nonneg, chk_sound, cert_ok ->
  [propext, Classical.choice, Quot.sound]; weight_rest -> [propext, Classical.choice].
- leanchecker --fresh KagomeHeisenberg rc=0 (66 s).
- lean/.lake removed before commit; git status showed exactly the 14 intended files.

## Fresh-clone verification (physics0_kagome_heisenberg_verify, since deleted)

- Clone of branch at faa5fe7; sha256sum -c SHA256SUMS: 13/13 OK.
- 3x R4 on 12-site in fresh clone: rc=0 (33/29/50 s), 0-byte stderr, stdout
  SHA-256 3d905c9d... exact match to recorded, mutations rejected 8 of 8, PASS.
- 1x R4 on 14-site in fresh clone: rc=0 (247 s), 0-byte stderr, stdout SHA-256
  30ddfa60... exact hash match to recorded, CERTIFIED e0 >=
  -447865601/1000000000 = -0.447865601, PASS.
- Under flock (MemAvailable 15 GiB, GPU 2 MiB): lake build rc=0 (24 s, zero
  warnings); #print axioms standard only; timeout 240 leanchecker --fresh
  KagomeHeisenberg rc=0 (60 s).

## Cleanup

- $HOME/.cache/pr_stage/physics0_kagome_heisenberg and
  $HOME/.cache/pr_stage/physics0_kagome_heisenberg_verify deleted after
  fresh-clone verification; glob physics0_kagome_heisenberg* confirmed clean.
- Staged/live PR body temp files and the axioms temp file deleted.
- Source directory unchanged except r4/ receipts refreshed and R4.txt
  regenerated by run_r4.py combine (raw format retained at source).

## Notes

- leanchecker --help / --version were never invoked (known RAM leak).
- All Lean commands serialized under flock $HOME/.cache/aletheia-pools/lean.lock
  with MemAvailable >= 10 GiB and GPU < 200 MiB checked first.
- PR #32 is OPEN; no review has been requested or received at receipt time.
