# Nanbeige4.3-3B quant PR receipt

- PR [Moissanite-Labs/quant #216](https://github.com/Moissanite-Labs/quant/pull/216), open against `main`.
- Branch `feat/nanbeige43-3b-triton-w4a16-dualloop`
- Commit `a71022e0116690a342ce871ad6846685039a0018`, verified against the live head.
- Seven files under `nanbeige43_w4a16/`. `SHA256SUMS` verified 6/6 payload files.
- CPU test and benchmark dry run each passed `-I -B`, `-I -O -B` and `-I -B -W error` with byte-identical stdout and empty stderr. The W4A16 head dry run also passed.
- CPU validation used a cache containing the four pinned upstream source and metadata files, with empty CUDA visibility. Zero GPU calls, Lean builds, cloud spend or model weights committed.
- `apros --dupes` exit codes were 0 for the staged README, 0 for the staged PR body and 0 for the live PR body. Each reported 0 errors and 0 warnings. The raw live body matched the staged file byte-for-byte.
- Hygiene scan found zero banned strings, bare assertions or secret patterns. Zero checkpoint files or Python cache artefacts. Verdict measurements are verbatim. The two local paths and two board UUIDs were redacted.
- Git diff check passed. The clone, staged and live body files, temporary CPU cache and test logs were removed.
