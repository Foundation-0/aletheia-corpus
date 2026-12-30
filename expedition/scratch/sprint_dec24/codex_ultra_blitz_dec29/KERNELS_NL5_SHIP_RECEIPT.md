# Kernels NL5 Ship Receipt

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/96
- Branch: `feat/complexspinor-multiscale-eq-router`
- Commit: `91a7f82f6b9048cc3d6c1cc95aaab432dfef6a9c`
- Directory: `studies/complexspinor-multiscale-eq-router/`
- Files: 49 (48 payload + SHA256SUMS)
- Total size: 740 KB (WEIGHTS=0, zero forbidden extensions, zero files > 2 MB)

## Independent CPU audit (source tree)

- Original `verify_astra34_gpu.py`: 3x R4 byte-identical, SHA-256 `b2222bed...a68e`, 0 stderr
- Original `mutate_astra34_gpu.py`: 3x R4 byte-identical, SHA-256 `fc0a9a2a...b5b1`, 0 stderr
- Original SHA256SUMS: all OK
- Inference code audit: zero hardcoded entity lists, relation dictionaries, templates, regexes, or gold offsets
- Router parameter count: 19,689 FP32 (256→24, 120→40, 200→40, 40→6, 9→32→3), 0 bytes core bloat
- CSV cross-check: NL_POOLED.csv sums to 7,573 (primary) and 7,581 (secondary), matching REPORT.md

## Staged verifier (self-contained, stdlib-only)

The original verifiers depend on excluded files (8.2 MB MUTATIONS.json, 4.2 MB PREDICTIONS.csv, weights/*.npz, raw/*.json). New self-contained scripts verify only the staged artifacts.

- `verify_multiscale_eq_router.py` 3x R4 SHA-256: `6b32cd9cbc55b6ea5d58c5795601fadd57f7244066c5e41d9a9c383502e01226` (byte-identical across all 3 modes)
- `mutate_multiscale_eq_router.py` 3x R4 SHA-256: `662558036298b880b1d1b3cffbc235610a5029bf33f3bd451c002df8170e2112` (byte-identical across all 3 modes)
- stderr: 0 bytes for both tools
- Mutation kill rate: 184/184 killed, 0 survivors

## Fresh-clone verification

- SHA256SUMS: 48/48 OK
- 3x R4 verify digest: `6b32cd9c...01226` (matches staged)
- 3x R4 mutate digest: `66255803...e2112` (matches staged)
- stderr: 0 bytes
- Leak scan: ZERO hits
- Em dash scan: ZERO hits
- Forbidden extensions: 0 files
- Files > 2 MB: 0 files
- Mutations: 184/184 killed, 0 survivors

## apros 0/0 gate

| File | Failures | Warnings |
| --- | --- | --- |
| README.md | 0 | 0 |
| REPORT.md | 0 | 0 |
| DEVELOPMENT.md | 0 | 0 |
| PR_BODY.md (staged) | 0 | 0 |
| PR body (live, re-fetched) | 0 | 0 |

## Leak gate

- Internal IDs (ASTRA-*, LPI-*, SOP-*, CS-*, EXP-*, KG-*): ZERO
- Model/vendor/agent names (codex, astra, openai, claude, opus, gemini, neon, mistral, vibe): ZERO
- Host paths (/home/, shahid): ZERO
- Em dashes (U+2014): ZERO
- @-mentions: ZERO (Python decorators and regex literals in code are not social mentions)
- PR footer: `Posted via an automated research workflow on behalf of ahrazzle.` present

## Cleanup

- `$HOME/.cache/pr_stage/kernels_nl5_eq_router/`: deleted
- `$HOME/.cache/pr_stage/kernels_nl5_fresh_verify/`: deleted
