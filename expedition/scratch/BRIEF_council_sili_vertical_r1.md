# Worker Brief: `council-sili-vertical-r1` — Blinded 2-Arch Non-Claude Audit of `Moissanite-Labs/sili-vertical` (`SOP-11b`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-14`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, clean snapshot lifecycle `SNAP_GONE=1`).

## Target
- Private repo **`Moissanite-Labs/sili-vertical`** (`main @ 534f36e5a0596d94d32423fccb624e38a87c0d3f`, local checkout `$HOME/Projects/expedition/repos/sili-vertical/`, receipt `scratch/SILI_VERTICAL_E2E_LIVE_RECEIPT.md` `sha256:f3a87bdf`).

## 1. Snapshot & Mechanical Checks
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/sili_vertical_r1_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R u+w`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Verify independently:
  - `WEIGHTS=0`, `ELF=0`, `0` secrets, `0` host paths, `0` internal IDs (`Track S*`/`KG-*`/`SOP-*`/`AUDIT-*`), `0` `Bend2` quarantined code.
  - C11 ASan+UBSan build (`-fno-sanitize-recover=all`, `stderr == ""`), `3x -I` bit-exact Python tests, `R5` controls (`>= 12`), Lean `CausalEndocrineGate` vs C11 parity, `aletheia audit-check --safety-scan --include-host-hygiene`.
  - Inspect C11/CUDA safety (`O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, `fstat`, integer overflow guards `b > limit || a > limit - b`, bounds checks on `.slqw v4` mmap / `packed_q5` KV / `lm_head` / `madvise` / NVML `Lock` + `not thread.is_alive()`, honest benchmark framing in `README.md`!).

## 2. Blinded 2-Architecture Non-Claude Panel (`H4`: ZERO Claude!)
- Run BOTH external CLIs via `scripts/ext_worker_run.py` (clean prompts — **0 model/vendor/tier/CLI names!**):
  1. **`qwen` CLI (`qwen4-max`)** (`--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
  2. **`vibe` CLI (`mistral-large-4-0`)** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)

## 3. Report & Conditional Badge Update (`SOP-11b`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_R1_DEC05.md` + critiques to `scratch/BLIND_AUDIT_SILI_VERTICAL_R1_CRITIQUES.md` (`aletheia audit-check PASS`).
- **IF `0 P0 | 0 P1` (`PASS`):** Post `[BLINDED PASS]` comment on `Moissanite-Labs/sili-vertical#1` (keep repo **private** until PI asks to open public!).
- **IF ANY `P0` or `P1`:** Report exact `file:line` findings for instant hotfix!
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, key findings or `#1` comment URL, report SHA) + `swarm_wait`.
