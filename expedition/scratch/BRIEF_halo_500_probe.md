# Brief: White Circle HALO `$500` API Access Setup, Key Hardening (`chmod 600`), & Live Endpoint Verification (`SOP-12`)

## Mission
The PI announced: *"great news, the white circle halo access is now available - api key in same folder with $500 of credits!!!"*
Securely verify the new HALO API key in `chabi/`, harden permissions, verify live HALO API access & available models/credits (minimal `$0` / `<$0.01` read-only smoke!), update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md`, and produce a clean integration receipt linking HALO `$500` access directly to our HALO Dec-13 Flagship #1 & Co-Entry #2!

## Hard Guardrails (ABSOLUTE ZERO-LEAK SECURITY!)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **NEVER print, echo, log, write to disk, or include in any file/stdout/stderr ANY secret, API key, token, or partial key prefix/suffix!**
- **Strictly `chmod 600`** the new HALO key file inside `$HOME/Projects/expedition/chabi/` (or wherever `chabi/` holds `meta.txt`/`tavily.txt`/`b10.txt` — locate via `ls -la` filenames only, NEVER `cat` keys to stdout!). Read keys strictly in-memory via Python `open(..., encoding="utf-8-sig").read().strip()`.
- **HARD `H4` ZERO-CLAUDE RULE:** Even if HALO exposes Claude models, NEVER route RL/post-training/quant/inference/HALO ML work to Claude — inspect ALL available non-Claude models (`Gemma-4-31B`, `Qwen4-35B-A3B`, `Qwen3.5`, `Muse-Glimmer`, `Nemotron`, `DeepSeek`, `GLM`, etc.)!
- **MINIMAL SPEND (`~$0.00`):** Run read-only model/credit/endpoint listing (`GET /v1/models`, balance/usage endpoint, or `whitecircle/halo` docs via `tools/tavily_client.py` / local `wc-spec`/`wc-opti` docs) + at most ONE tiny `max_tokens=4` smoke call ONLY if needed to verify auth `200 OK`!
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`.**

## Exact Steps
1. Locate the new HALO key file in the same folder as `tavily.txt` / `meta.txt` / `b10.txt` (`chabi/`), enforce `chmod 600`, and verify file permissions (`-rw-------`).
2. Check existing HALO repo/docs in `$HOME/Projects/wc-spec`, `$HOME/Projects/wc-opti`, and `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (bounded `<=120L` slices) to determine the exact HALO API base URL, auth header, endpoints, and competition submission/eval rules (`whitecircle/halo@competition`, DEADLINE `2026-12-13`).
3. Write a reusable, zero-leak stdlib Python client `$HOME/Projects/expedition/tools/halo_client.py` (modeled cleanly after `tools/tavily_client.py`: `utf-8-sig` in-memory key read, `O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, `0` key logging, `3x -I` bit-exact, `0` bare `assert`s) and run a read-only live auth & model-list check (`200 OK`!).
4. Update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` cleanly adding **White Circle HALO API: `$500.00` LIVE (`chmod 600`, `tools/halo_client.py`)** + available models/endpoints/rates!
5. Write receipt to `$HOME/Projects/expedition/scratch/HALO_500_SETUP_RECEIPT.md` mapping how this `$500` HALO credit unlocks BOTH:
   - **Flagship #1 (`Proof-Carrying Loom` + `T1` `Hodge-Curl+D³+DetReduce-TSD` + `Gemma-4` Commitment Tuning + Pure-`Init` Lean `4.36.0` `gVisor` `Oracle-Lock`)**
   - **Co-Entry #2 (`Exo-MDE CST` + `R6/R7` Zone-B PDF Airlock + `ft-meta` pre-Dec-9)**!
6. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/HALO_500_SETUP_RECEIPT.md --safety-scan --include-host-hygiene` AND on `tools/halo_client.py` (`PASS`, **`0` secrets, `0` leaks, `0` host paths**!).
7. In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt/client paths, SHA-256s, auth status, available model families (non-Claude!), and credit balance confirmation, then call `swarm_wait`.
