# KERNELS SPANCONF 256K SHIP RECEIPT

- PR URL: https://github.com/Moissanite-Labs/kernels/pull/100
- PR number: 100 (title: Add ComplexSpinor span-confidence 256K eviction study)
- Commit SHA: f341bcbc5b66fc9161fb709235cc97c6fe5d5c3e
- Branch: feat/complexspinor-span-confidence-256k (base: main)
- Target directory: studies/complexspinor-span-confidence-256k/
- File count: 101 (100 sealed in SHA256SUMS + SHA256SUMS itself)
- Total bytes: 1,379,643 (< 2 MiB = 2,097,152)
- WEIGHTS=0: confirmed (no .pt/.pth/.bin/.safetensors/.onnx/.gguf/.ckpt/.npz/.npy;
  verifier hygiene check enforces it; RAW_OMISSIONS_PROVENANCE.json records weights: 0)
- Raw omissions: DEVICE_OPS.csv (15,012 rows) and PR.csv (141,009 rows) replaced by
  DEVICE_OPS_SUMMARY.csv / PR_SUMMARY.csv; raw row counts + SHA-256 pinned in
  RAW_OMISSIONS_PROVENANCE.json
- SHA256SUMS: 100/100 OK (staged and fresh clone), LC_ALL=C sort
- 3x R4 parity (fresh clone, CUDA hidden, exit 0, 0 stderr, byte-identical stdout):
  - verify_study.py: 3/3 identical, SHA256 1ed8475049c0be358c33f7fd1e80b4d8148fd424ad56e42acaed03ea3af83351
  - mutate_study.py: 3/3 identical, SHA256 c17ee13e89fdd9a75e80b055ba3c17e060f77f7b981cc5a9bec55222a3576cf5
  - run_r4.py normal mode: R4.json receipt matches fresh recomputation
- Mutation campaign: 178 attempted, 178 killed, 0 survivors, 178 families
  (MUTATIONS.json ledger 285d519759ffe7eca819684298d48e8178b963168b266e6dfeca01bf3b2ae7a3)
- Verifier: pure stdlib, zero bare asserts, zero GPU; recomputes all headline metrics
  (5,184-prompt SPANCONF-32/unlimited parity, 53,152->98 = 542x suppression, 11,520-prompt
  zero archive regression, 15/15 + 5/5 serving wins, 348,968.7/350,395.2 tok/s,
  58.36x/58.60x, 5,944.57/5,941.73 tok/J, 43.744 MiB) plus all honest negatives
  (CONTGATE-32 G4 fail 19+21 = 30 distinct, FIFO-128 cliff falsified 67-113 < 128,
  S5 geometry dependence, WikiText sensitivity 275/292, negation blindness 173/198)
- apros gate (--dupes --strict), 0 failures / 0 warnings:
  - staged README.md, REPORT.md, REPRODUCE.md: 0/0
  - staged PR body: 0/0
  - live PR body (re-fetched via gh pr view 100): 0/0, exact footer present
  - fresh-clone README.md, REPORT.md: 0/0
- Leak scan (staged and fresh clone): 0 hits for /home/, ASTRA/astra, LPI-, SOP-,
  EXP-Q, CS-[0-9], AUDIT-, KG-, W18-/W19-, Codex, Claude, Gemini, Mistral, OpenAI,
  Anthropic, DeepMind, Opus, aletheia, em/en dashes; 0 @-mentions in prose files;
  0 secret patterns
- Fresh-clone verification: PASS (clone of branch into
  $HOME/.cache/pr_stage/kernels-spanconf-256k-verify; sha256sum 100/100; 3x R4
  parity byte-identical to staged runs; run_r4 receipt match; gates 0/0; leak 0)
- Staging cleanup: $HOME/.cache/pr_stage/kernels-spanconf-256k/ and
  $HOME/.cache/pr_stage/kernels-spanconf-256k-verify/ deleted completely after
  verification passed
