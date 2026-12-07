# Brief: Flip All 6 Audited Core-8F Hugging Face Models Live Public (`SOP-13`)

## Objective
Flip all **6 R2-audited (`CLEAR_FOR_PUBLIC_HF`, `P0: 0 | P1: 0`)** Core-8F `.slqw v5` model repos under `ahrazzle/*` from `private=True` to **`private=False`** (PI-approved), verifying exact SHA pin pre-flip and unauthenticated public HTTP 200 post-flip.

## Exact Pinned Repos (Verify Pre-Flip SHA Prefix — Abort Any Mismatch!)
1. `ahrazzle/siligptoss-20b-v2` — expected SHA prefix `fba8bacb`
2. `ahrazzle/silimistral-24b-v2` — expected SHA prefix `480215a1`
3. `ahrazzle/silinemotron35-30b-v2` — expected SHA prefix `556f806b`
4. `ahrazzle/silimuse-30b-v2` — expected SHA prefix `32db33cb`
5. `ahrazzle/siligemma4-31b-v2` — expected SHA prefix `63608254`
6. `ahrazzle/siliqwen4-v2-b2pro` — expected SHA prefix `2c8db332`

## Mandatory Guardrails
- **ZERO repo content mutations** — flip the exact R2-audited SHAs above!
- **ZERO weight downloads (`WEIGHTS=0`)**, `$0.00` HF Jobs spend (`hf jobs ps = []`), `0` secrets printed, `PYTHONDONTWRITEBYTECODE=1`, `0` host path leaks in receipt/log.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (never `/usr/bin/python3`) with `huggingface_hub.HfApi().model_info(...)` and `update_repo_visibility(repo_id=..., private=False, repo_type="model")` (or `hf` CLI).
- Run standalone network commands cleanly if using unsandboxed calls.

## Execution Steps
1. Verify all 6 repos exist, are currently `private=True`, and match their exact expected SHA prefix (`fba8bacb`, `480215a1`, `556f806b`, `32db33cb`, `63608254`, `2c8db332`). Abort if any SHA drifted!
2. Flip all 6 repos to `private=False` via `HfApi().update_repo_visibility(..., private=False, repo_type="model")`.
3. Verify **post-flip live public accessibility** (unauthenticated HTTP HEAD/GET with **no** Authorization header!):
   - `HfApi(token=False).model_info(repo_id)` confirms `private == False` and SHA unchanged for all 6/6.
   - Unauthenticated `https://huggingface.co/<repo_id>` and raw `README.md`, `LICENSE`, `SHA256SUMS`, `verification_receipt.json` return `HTTP 200` for all 6/6.
   - Also check `ahrazzle/SilInkling-2.0` (`72792978`) and `ahrazzle/SiliGoedel-V3` (`c2ad878f`) are still `private == False` (`HTTP 200`) so all **8/8 Core-8F** models are confirmed live public!
4. Confirm `hf jobs ps` is empty (`[]`) and `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
5. Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_CORE6_PUBLIC_LIVE_RECEIPT.md` (exact full 40-char SHAs, public URLs, unauthenticated HTTP 200 check table, `8/8` Core-8F public summary, `0` internal IDs or host paths) and append a concise `SHIP-HF-CORE6-PUBLIC` entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
6. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_CORE6_PUBLIC_LIVE_RECEIPT.md --safety-scan --include-host-hygiene` -> `PASS`. Confirm `PYCACHE=0`.

## Done Criteria
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (6/6 public URLs + full SHAs + `8/8` Core-8F public status + receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
