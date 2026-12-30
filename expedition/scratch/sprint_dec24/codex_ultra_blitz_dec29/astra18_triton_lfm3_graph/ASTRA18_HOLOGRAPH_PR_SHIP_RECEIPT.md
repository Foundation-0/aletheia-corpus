# HoloGraph-Router PR ship receipt

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/95 (OPEN, ready, non-draft)
- Title: Live LFM3-1.7B + HoloGraph-Router certified deterministic routing study
- Branch: feat/holograph-router-lfm3-live
- Commit SHA: a1c1d84f4715e8288c9e6db0e51ab24534ce51b5
- Package: studies/holograph-router-lfm3-live/ (10 files)
- SHA256SUMS: 9/9 entries pass (manifest excludes itself), locally and in fresh clone
- Verifier output (1,120/1,120 certified, 0/840 flips, 560/560 contrasts,
  512/512 fuzz = 448 passthrough + 64 certified, tables reconciled):
  status PASS, cpu_only true, weights 0
- 3x R4 parity (-I -B, -I -O -B, -I -B -W error): byte-identical stdout,
  empty stderr, exit 0 in all modes, locally and in fresh clone
- 3x R4 stdout SHA-256: 303870b7817cd9ef0ae147897c3faaf06a4fa5f2603c563ef318c2b395b66148
- Mutations: 150/150 killed, 0 survivors (116 witness mutants; 114 caught by
  router certify, 116 by the independent oracle)
- apros gate --dupes --strict: README.md 0/0, REPORT.md 0/0, PR body 0/0;
  live PR body re-fetched via gh and re-gated: 0/0
- Hygiene scan (all 10 files): 0 /home/ paths, 0 forbidden IDs, 0 vendor or
  CLI names, 0 em dashes, 0 bare asserts, 0 @-mentions, 0 weight files,
  WEIGHTS=0 declared; verifier self-scan reports the same zeros
- Provenance: original host preregistration SHA-256
  973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e cited in
  REPORT.md and pinned as the seal field in VERDICTS.json; no sealed host
  file was edited or shipped
- Scope honesty: 12-token greedy two-shot budget (base 275/1,120 with 524
  format failures) and GPU-board-only 5686.95x energy ratio excluding CPU
  power are stated in README.md, REPORT.md and the PR body
- Stage dir [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra18_holograph_ship/ deleted
  with rm -rf after fresh-clone verification and live-body re-fetch;
  deletion confirmed (path no longer exists)
- Constraints honored: CPU only (CUDA_VISIBLE_DEVICES=""), no GPU, no Lean,
  zero model weights, clone staged only under .cache/pr_stage, never /tmp
