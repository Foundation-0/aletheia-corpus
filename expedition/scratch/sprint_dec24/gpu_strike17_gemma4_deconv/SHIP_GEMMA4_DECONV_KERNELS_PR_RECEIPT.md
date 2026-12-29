# Ship receipt: Gemma 4 E4B IT deconvolution study

- PR: https://github.com/Moissanite-Labs/kernels/pull/80 (branch `study/gemma4-e4b-lut4-multiband-deconv`, OPEN)
- Head commit: `df457b2b1c9150e6631b952be3b619393dd37689`
- Author: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`
- CI: `gh pr checks 80` = 25/25 SUCCESS (Analyze actions/python, CodeQL, cpu-build-and-hygiene, 21 matrix jobs)
- Issue #52 ping-pong comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8166872436
- HF model: https://huggingface.co/ahrazzle/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv at `44f52a54`
- SHA256SUMS: 44/44 OK in working tree; 44/44 OK in clean `git archive HEAD` extraction
- R4 tests (`tests/test_gemma4_deconv_invariants.py`): 6/6 OK in each of `-I -B`, `-I -O -B`, `-I -B -W error` (18/18 total)
- Leak grep: 0 hits across 14 banned patterns; 0 weight files (`safetensors`, `bin`, `pt`, `gguf`, `npz`)
- apros `--dupes --strict`: 0 failure(s), 0 warning(s) on `README.md`, `M1_MAX_CROSSVAL_DIRECTIVE.md`, `protocol.md`, live PR #80 body, #52 draft, and live #52 comment
- Cleanup: `ship_work/` deleted completely after all checks passed
