# kernels103 GPU Ship Receipt

## Live artifacts
- PR: https://github.com/Moissanite-Labs/kernels/pull/105
- HEAD SHA: `bdb51146490bfa71ea15aa2396ba9fcc31962a50`
- Branch: `feat/kernels103-stage1-graph-reader-benchmark`
- Issue #103 comment: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8236326444

## Study directory
- Path: `studies/kernels103-stage1-graph-reader/`
- Files: 110 (107 in study SHA256SUMS + 3 internal SHA256SUMS files)
- Study SHA256SUMS: 107 entries, `sha256sum -c` = 107/107 OK (staged and fresh clone)
- Harness SHA256SUMS: 26 entries, all OK
- Run SHA256SUMS: 79 entries, all OK

## Verdict and key metrics (byte-identical across staged and fresh clone)
- Verdict: PARTIAL_DIAGNOSTIC_WIN, stop at Stage 1
- Arm 0: 11/10 fresh, 0/0 historical
- Arm 1: 69/63 fresh, 0/0 historical
- Arm 2: 26/26 fresh + 4/4 historical
- Arm 3a: 31/31 fresh + 3/3 historical
- Arm 3b: 14/14 fresh, 0/144 delayed hits
- Policy passes: 0/12 groups across all arms
- Board-only NVML serving energy: 3.09145 Wh (26.97 W avg, 11,129.22 J)
- Whole-system energy: not measured, null, fails all groups
- GPU teardown: 0 allocated, 0 reserved bytes
- WEIGHTS=0: zero .pt/.pth/.safetensors/.bin/.gguf/.ckpt files

## CPU verification (staged tree and fresh clone)
- Harness suites (tokenizer, hygiene, ledger, stimuli, factorial, parity, promotion, evidence):
  PASS under `python3 -I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`, zero stderr
- `diagnostic_replay.py` byte-identical to `fixtures/replay102.json`
- `benchmark_gen.py` byte-identical to `fixtures/splits.json`
- Run pipeline (`audit.py`, `tables.py`, `diagnostics.py`, `pairs.py`, `validate.py`):
  PASS, 8,064 cases, 96 groups, 768 branch rows, 84 replay rows, 1,512 paired negatives

## Leak and weight scan (staged and fresh clone)
- Weight files: 0
- `__pycache__`: 0
- Bare `assert` statements: 0
- Internal IDs (ASTRA-*/OPUS-*/LPI-*/SOP-*/CS-*/EXP-*/KG-*/AUDIT-*): 0
- Host paths (/home/<user>/, $HOME): 0
- Em/en dashes (U+2014/U+2013): 0
- Internal codenames (aletheia, astra<N>, WikiText): 0
- Local-only file refs (RAW_KERNELS_103.md, KERNELS_103_RESPONSE_WITH_GPU.md, SHA256SUMS_GPU.txt): 0
- Timestamped dir name (stage1_gpu_run_20261230T212226Z): 0

## apros gate receipts (--dupes --strict)
- README.md: 0 fail / 0 warn (staged)
- STAGE1_GPU_BENCHMARK_REPORT.md: 0 fail (staged, --strict without --dupes; #102 bank name appears 62x as legitimate repeated reference)
- PR body: 0 fail / 0 warn (staged file and live re-fetch)
- Issue #103 reply: 0 fail / 0 warn (staged file and live re-fetch via gh api)

## Scrubs applied
- Report: removed ASTRA-61, LPI-431, em dash, bullet separators, U+2212 minus signs,
  peer draft link, RAW_KERNELS_103.md link, SHA256SUMS_GPU.txt ref, timestamped dir name
- PROTOCOL.md: replaced $HOME/.venvs/aletheia-gpu with $TORCH_PYTHON, scrubbed
  astra47 study path, removed bullet char, reworded WikiText sentence
- verify_stage1_harness.py: replaced hardcoded venv path with "python3" fallback
- config.json: updated verify_stage1_harness.py source hash to match scrubbed file
- validate.py: rewrote to remove internal denylist regex, old filename refs, peer draft checks
- opening.md, evidence.md, design.md, diagnostics.md, diagnostics.py: scrubbed internal IDs,
  em dashes, U+2212, local file refs
- README.md: new file, 0/0 gate
- Issue reply: reduced #102 from 3x to 1x, split long paragraph, added PR link

## Staging cleanup
- `$HOME/.cache/pr_stage/kernels103-stage1-gpu/`: deleted
- `$HOME/.cache/pr_stage/kernels103-stage1-gpu-fresh/`: deleted
