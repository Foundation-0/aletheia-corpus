# HF Publish Staging & Dry-Run Verification Receipt (`M1`–`M6`)

- **Date:** 2026-12-01
- **Staging Root:** `$HOME/hf-releases/hf-publish/` (`WEIGHTS=0` / `ELF=0` in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/`)
- **Live Uploads Executed:** `0 / 6` (staging + `--dry-run` only; ready for parallel non-Claude external CLI uploads)
- **HF Auth Verified:** `user=ahrazzle orgs=M-Labs`
- **Format Upgrade (Zero-Pickle Fleet):** All 6 models ship zero-pickle UTF-8 INT8 JSON (`*_int8.json`, zero `.pt` / zero `.so` / zero private `data/` logs). M3/M4/M6 vocabularies and M3 anchor labels are SHA-256-prefix16 hashed/anonymized with `0` collisions and bit-exact numerical parity vs sealed checkpoints.

## 1. Per-Repository Dry-Run, Audit-Check & Parity Matrix

| Repo (`ahrazzle/...`) | Params | Weight File (Bytes) | Weight SHA-256 | Staged Files / Total Bytes | `3x -I` Self-Test | Parity vs Sealed | `--dry-run` | `audit-check --safety-scan` |
| :--- | ---: | :--- | :--- | ---: | :---: | :--- | :---: | :---: |
| `aletheia-homing-cx` | `20,481` | `homing_cx_int8.json` (`88,651 B`) | `1bcfc3b47e79...` | `7` / `140,094 B` | `PASS` (`-I -S -B` + C11 `-Werror`) | Byte-identical (`0.0`) | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| `aletheia-vacuity-radar` | `667,215` | `m2_radar_int8.json` (`909,537 B`) | `4280e7388fb1...` | `6` / `945,938 B` | `PASS` (`3x -I`) | `max_diff = 0.000e+00` (`n=25`) | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| `aletheia-operator-fingerprint` | `502,764` | `m3_operator_fingerprint_int8.json` (`859,703 B`) | `27e60215980a...` | `6` / `897,394 B` | `PASS` (`3x -I`) | `max_cos_diff = 0.000e+00` (`n=25`) | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| `aletheia-steelman-lens` | `599,560` | `m4_steelman_lens_int8.json` (`854,057 B`) | `d7ea412f5553...` | `6` / `887,413 B` | `PASS` (`3x -I`) | `max_prob_diff = 4.965e-07` (`n=25`) | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| `aletheia-lean-triage` | `239,242` | `model_int8.json` (`364,642 B`) | `695ffb20ad02...` | `6` / `480,506 B` | `PASS` (`-I -S -B` pure stdlib) | `<= 1.000e-06` vs PyTorch | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| `aletheia-harness-oracle` | `87,081` | `model_int8.json` (`119,709 B`) | `611c2c73aaed...` | `6` / `261,126 B` | `PASS` (`-I -S -B` pure stdlib) | `max_prob_diff = 0.000e+00` (`n=181`) | `PASS (0)` | `PASS` (`0` leaks / `0` findings) |
| **Fleet Total** | **`2,116,343`** | **`3,196,299 B` (`3.0482 MiB` JSON)** | `6 / 6` pinned | **`37` files / `3,612,471 B` (`3.4451 MiB`)** | **`18/18` + `3/3 -S` PASS** | **Bit-exact** | **`6/6 PASS`** | **`6/6 PASS`** |

## 2. Prepared External-CLI Upload Prompts (Zero Vendor/Model/CLI Names)

1. `$HOME/Projects/expedition/scratch/HF_UPLOAD_PROMPT_1.md` -> `ahrazzle/aletheia-homing-cx` + `ahrazzle/aletheia-vacuity-radar` -> receipt `HF_UPLOAD_RECEIPT_1.md`
2. `$HOME/Projects/expedition/scratch/HF_UPLOAD_PROMPT_2.md` -> `ahrazzle/aletheia-operator-fingerprint` + `ahrazzle/aletheia-steelman-lens` -> receipt `HF_UPLOAD_RECEIPT_2.md`
3. `$HOME/Projects/expedition/scratch/HF_UPLOAD_PROMPT_3.md` -> `ahrazzle/aletheia-lean-triage` + `ahrazzle/aletheia-harness-oracle` -> receipt `HF_UPLOAD_RECEIPT_3.md`

## 3. Verified Non-Claude Shell-Capable External CLI Flags (Live Hub Network + Bash)

- **`vibe` (`$HOME/.local/bin/vibe`, supported by `ext_worker_run.py --cli vibe`):**
  `vibe --workdir <CWD> --trust --auto-approve --output json --max-turns 48 --time-limit 600 --prompt-file <PROMPT> --model mistral-large-4-0` (or `zai-glm-5-3`). Shell + network enabled under `--auto-approve --trust`.
- **`opencode` (`opencode`, supported by `ext_worker_run.py --cli opencode`):**
  `opencode run --auto --format json --model opencode-go/deepseek-v4-pro "<PROMPT_TEXT>"` (or `opencode-go/qwen4-max`, `opencode-go/kimi-k3.1-pro`). Shell + network enabled under `--auto`.
- **`qwen` (`qwen`, supported by `ext_worker_run.py --cli qwen`):**
  `qwen -m qwen4-max --approval-mode yolo --chat-recording=false --max-session-turns 48 --max-wall-time 600s --fallback-model deepseek-v4-pro-0813,glm-5.3 -o stream-json -p "<PROMPT_TEXT>"`. Shell + network enabled under `--approval-mode yolo`.
- **`hermes` (`hermes`, supported by `ext_worker_run.py --cli hermes`):**
  `hermes chat --query-file <PROMPT> --oneshot -Q --max-turns 48 --run-budget 600 --in <CWD> [--yolo] [-m <MODEL>]`.
- **`muse` (`muse`, caveat on `ext_worker_run.py`):**
  `ext_worker_run.py --cli muse` keeps OS sandbox (`--sandbox-network proxy-only`), which can block live `hf upload`. Direct live-upload invocation requires `--disable-sandbox --disable-approval --trust-workspace --workspace <CWD> --prompt-file <PROMPT> --json` (or `--yolo`).
- **`grok` (`grok`, direct CLI only, not in `ext_worker_run.py`):**
  `grok agent -m grok-4.7-build-fast --always-approve --sandbox disabled --cwd <CWD> "<PROMPT_TEXT>"`.

**Recommended Parallel Dispatch (3 Independent Non-Claude Families via `ext_worker_run.py`):**
- Worker 1 (`HF_UPLOAD_PROMPT_1.md`): `--cli vibe --model mistral-large-4-0`
- Worker 2 (`HF_UPLOAD_PROMPT_2.md`): `--cli opencode --model opencode-go/deepseek-v4-pro`
- Worker 3 (`HF_UPLOAD_PROMPT_3.md`): `--cli qwen --model qwen4-max` (or `--cli hermes`)
