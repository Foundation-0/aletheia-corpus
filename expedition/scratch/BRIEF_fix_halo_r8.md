# HALO Flagship #1 + Co-Entry #2 R8 Live-Runtime Fix (Close All 5 Preflight Blockers!)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_RECEIPT.md` FIRST (bounded slices) — `run-halo-flagship` (`#6617`) halted fail-closed with `$0.00` spent and caught **5 exact live-runtime blockers**!

## Hard Safety Guardrails
- **ZERO SECRET LEAKS:** Never print, echo, log, or commit `chabi/halo.txt` or `chabi/meta.txt` or Modal tokens.
- **ZERO PAID GPU LAUNCH (`$0.00`):** Do NOT launch H200 containers or burn paid Modal/HALO credits in this fix pass — verify locally against real installed HALO `v1.3.0` parser/renderer + Modal profile metadata (`modal app list`, `modal secret list`, `modal volume list`)!
- **NEVER TOUCH/MERGE `wc-showcase#1`!**
- **H4 NO-CLAUDE:** Zero Claude usage.

## Exact Blockers to Close (All 5 + R7 P2 Hygiene)
1. **Code Blocker 1 (`P0` — `modal_halo_orthtriad_h200.py:737-738`):**
   - Replace rejected `eval_dataset:` YAML key with HALO `v1.3.0`-valid `test_size: 0.1` (and verify EVERY generated YAML key against the REAL installed `HaloArgumentParser(allow_extra_keys=False)` in `halo`!).
   - Add a real R5 unit test that parses EVERY generated YAML (`smoke-1h`, `flagship1-8h`, `coentry2-3h`) through real `HaloArgumentParser(allow_extra_keys=False)`!
2. **Code Blocker 2 (`P0` — `:893,964-969` & `coentry2` JSONL):**
   - Convert `completions` schema from `list[str]` to HALO `v1.3.0`-valid `list[list[dict]]` (e.g., `[[{"role": "assistant", "content": ...}]]` — check exact `render_prompt_completions` source in installed `halo` package!) across BOTH `flagship1` AND `coentry2` datasets/validators!
   - Add a real R5 unit test that runs BOTH `flagship1` AND `coentry2` dataset samples through REAL `halo` `render_prompt_completions` with `0` `TypeError`!
3. **Cache Blocker 3 (`P1` — `:337-352`):**
   - Fix the HF cache verifier/loader so shared `hf/hub/blobs/` symlinks on `loom-hf-cache` (`Gemma-4-31B-it @ 842da379`) resolve safely within the trusted HF cache root (checking `realpath` stays inside `hf_home/hub/blobs/`, rejecting any escape symlink!). Add R5 symlink-inside-blobs PASS + symlink-escape FAIL tests!
4. **Infra Blocker 4 (Modal **`ahraz-arifuddin`** `$212` Profile ONLY — NEVER `mlabs`!):**
   - Check `modal profile list` and confirm we target ONLY `ahraz-arifuddin` (`$212` credit balance, NOT `mlabs` `$4.57`!).
   - Check `modal --profile ahraz-arifuddin secret list` and `modal --profile ahraz-arifuddin volume list` (read-only first!).
   - If `whitecircle-halo-api` secret is missing on `ahraz-arifuddin`, create it securely via Python reading `chabi/halo.txt` `0600` (passing via `subprocess` env/args cleanly WITHOUT printing or logging the key, verifying `LLM|` is NOT in it!).
   - Check how `loom-hf-cache` & `wc-spec-scale-cache` are set up on `ahraz-arifuddin` (create `wc-spec-scale-cache` volume on `ahraz-arifuddin` if needed and upload only the small local dataset pack `269/29` if supported — zero GPU cost!).
   - Enforce `--modal-profile ahraz-arifuddin` default / fail-closed guard so the launcher NEVER accidentally bills `mlabs`!
5. **Infra Blocker 5 (White Circle Deployment Policies — `ERR_HALO_UNLINKED_POLICIES`):**
   - Inspect `wc-opti` + `LIVE_HALO_FLAGSHIP_RECEIPT.md` + read-only WC API responses (using `chabi/halo.txt` safely, 0 secrets logged!) to check:
     (a) Are there OTHER deployments/environments in our WC account that ALREADY have output policies linked?
     (b) Does WC API expose a documented endpoint to list/link policies, OR does linking output policies to `Default` (`23ef9924-f657-4a65-a67d-08a0593e4207`) strictly require the White Circle web dashboard?
   - Document the EXACT status (and if a web-UI click is required, give the exact 2-line URL/steps for the PI!).
6. **Also Close R7 P2 Backlog (`AUDIT_HALO_ORTHTRIAD_R7_DEC05.md`):**
   - `halo_client` `" \ufeffLLM|"` direct normalization (`strip()` + `\ufeff` strip before `LLM|` check), `int(spent_micros)` strict type check, direct `snap_dir` symlink check, `rem_timeout_s` finite check, verifier `"pass": True`, re-entrant stream-count accounting.

## Verification Gates
- Run ALL existing tests + new real `HaloArgumentParser` & `render_prompt_completions` + blobs-symlink tests (`3x -I -B`, `100%` bit-exact!).
- Run `aletheia audit-check` PASS (`PYCACHE/LAKE/WEIGHTS=0`, `0` secrets/host paths).
- Confirm `modal app list` = `0` on BOTH profiles (`ahraz-arifuddin` & `mlabs`).
- Commit & push cleanly to `wc-opti` (and `wc-spec` only if needed; NEVER touch `wc-showcase#1`!).
- Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_R8_FIX_RECEIPT.md` with exact commit SHA, test counts, Blocker 1–5 resolution status (explicitly stating whether Blocker 5 is resolved OR needs a 10s WC dashboard click from PI!), and SHA-256.
- Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
