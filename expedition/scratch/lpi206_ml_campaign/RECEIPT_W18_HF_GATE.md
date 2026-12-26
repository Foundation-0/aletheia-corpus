# RECEIPT W18-HF-GATE-V2 — 10-rule fail-closed HF consumer gate + LPI-225 3-tier policy

- Gate: `scripts/verify_hf_consumer_gate.py` — SHA-256 `61e3123e36d95c25d9404e40db47ab1309f33159575aadfcde67d7fbfd6a3f90`
- Tests: `scripts/test_verify_hf_consumer_gate.py` — SHA-256 `5e5336064359efb8c8a918483f9ca49806c381f3af1150d27641b2605a78fabd`
- Rules R1..R10 (flagship, all enforced): effective-bpw truth; no sub-16-bit label on >=16-bit storage; measured peak memory separate from download; consumer-tier claim requires peak <= 0.90x tier; [RESEARCH-ONLY] + min hardware outside envelope; zero-custom-loader drop-in recipe; upstream runtime evidence or CUSTOM RUNTIME first line; matched-byte baseline + SHA-256; falsifiable quality protocol (metric/dataset/n/seed/CI); manifest/size/dtype/params/license consistency vs live siblings. Plus HYG card/tag hygiene (internal IDs, wave IDs, /home/ paths).
- Tier `flagship` (default): ALL R1..R10 + HYG must pass.
- Tier `research-iteration`: requires YAML tag `research-iteration` + factual non-flagship note; exempt from R3/R4/R6/R7; still enforces R1, R2, R5, R8, R9, R10 + HYG.
- Tier `archived-research`: requires YAML tag `archived-research` + archived banner; collections MUST be empty (fails closed otherwise); R1..R10 exempt, HYG still enforced.
- Fail-closed: missing/unparseable/unreadable field = FAIL, never skip; exit 0 only when every staged repo passes.
- CLI: `--stage-dir <dir>`, `--audit-json <path>`, `--expect N`, `--self-test` (25 built-in checks).
- `3x R4` on `--self-test`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — all exit 0, SELF-TEST PASS (25/25), byte-identical output (verified with cmp).
- `3x R4` on test file: same three configs — all exit 0, TESTS PASS (40/40), byte-identical output (verified with cmp).
- Regressions covered: `Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw` (custom BF16-expanding loader) FAILs flagship on R4/R5/R6/R7; `Gemma-3-27B-...-4.5bpw-GGUF` (52.74 GB F16) FAILs flagship on R1/R2/R10; both PASS as `archived-research` only when `collections == []` and FAIL as `archived-research` when in any collection.
- Bare `assert` count: 0 in both scripts (grep-verified); tests use unittest assertion methods with a deterministic result collector.
- Run logs: `scratch/lpi206_ml_campaign/w18r4_run/*.out` (6 files, pairwise cmp-identical per script).
