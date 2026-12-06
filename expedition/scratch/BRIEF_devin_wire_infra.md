# Brief: `devin-wire-infra` — Wire Devin CLI (`fusion` = Astra 6.2 + SWE-2.1) & Mistral `$100` API / Doubled Vibe Into Aletheia

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/scratch/DEVIN_CLI_SETUP_RECEIPT.md` (`sha256:faa6fd38...`).

## PI Directive (Active Now — Weekly Devin Quota Resets in ~9 Hours, 2026-12-06 ~02:03 CST!)
1. **Devin CLI (`devin 3000.16.16`) is now authenticated (`devin auth status` = `Logged in (via Devin)`, `ahraz`).**
   - PI set default model to **`fusion`** (`GPT-6.2 Astra` main + `SWE-2.1` sidekick).
   - **`SWE-2.1`** (`swe-2-1-low`/`medium`/`high`/`xhigh`/`max`) is post-trained for coding from Kimi K3.1 Pro and currently has **unlimited usage (0 quota consumption)**.
   - Entire Devin weekly limit resets in ~9 hours — we need working headless CLI wiring & verified smoke tests ASAP so sprints can burn `fusion` (`GPT-6.2 Astra` + `SWE-2.1`) hard!
2. **Mistral API `$100.00` credit added (30-day expiry -> `~2027-01-04`)**, token at `$HOME/Documents/aletheia/setup/chabi/mistral.txt` (`chmod 600` already set), PLUS a new Mistral account doubling Vibe CLI usage limits.

## Absolute Safety & Hygiene Constraints
- **NEVER read, print, copy, or log secrets** (`credentials.toml`, `chabi/mistral.txt`, or any `chabi/*` file). Any Mistral `/v1/models` check MUST read `chabi/mistral.txt` strictly in-memory inside Python (`$0.00` GET `/v1/models` ONLY — zero chat completions/spend) and print ONLY model IDs/metadata, NEVER the token or key prefix!
- **Strict `H4` Enforcement:** Devin exposes `claude-*` models (`claude-fable-*`, `claude-opus-*`, `claude-sonnet-*`, `claude-haiku-*`). The `devin` adapter in `ext_worker_run.py` MUST fail-closed (`rc=2`) on any `claude`/`opus`/`sonnet`/`haiku`/`fable` model when `H4` is active (or whenever RL/quant/inference/HALO/Meta/arch is audited), and MUST also block `gpt-*-luna` per Rule 11!
- **`AGENTS.md` Hard Byte Cap:** `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` MUST remain **`< 24,000 B`** (currently `23,942 B` — swap exhausted Grok entry cleanly for Devin `fusion`/`gpt-6.2-astra`/`swe-2.1` + note Mistral `$100`/doubled Vibe!).
- **Backup before plugin edits**, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, zero `[REDACTED_SECRET:unix_home_path]` leaks in plugin files.

## Required Tasks
1. **Inspect Devin Non-Secret Config & Exact `fusion` Invocation:**
   - Check non-secret Devin config (`~/.config/devin/`, `devin config --help`, `devin -p --help`) to see how PI's `fusion` default is configured and whether omitting `--model` uses `fusion` automatically (or if there is an explicit `--model` / `--config` flag for `fusion` vs `swe-2-1-high` / `swe-2-1-xhigh` / `gpt-6-2-astra-medium`).
   - Confirm exact read-only permission JSON config denying `edit`/`exec`/`fetch` (while permitting `read`/`grep`/`glob`/`ls`) so blinded audits run strictly read-only!
2. **Wire `devin` Into `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:**
   - Add `devin` CLI support (replacing/alongside `grok`) with:
     - Pre-flight `devin auth status` check (fail-closed `rc=2` if unauthed — never hang `RC=124`!).
     - Clean headless flags (`devin -p --prompt-file <F> --respect-workspace-trust false --process-model in-process --verbosity 0 --permission-mode normal --config <ro.json>` + optional `--model <M>` when requested, omitting `--model` for PI's `fusion` default, or passing verified `fusion` flag).
     - Strict `H4` block on `claude*`/`opus`/`sonnet`/`haiku`/`fable` and Rule-11 ban on `gpt-*-luna`.
     - Clean stdout/stderr/exit-code capture & timeout handling.
3. **Run 2 Live Read-Only Smoke Tests (Verify Exact Invocation!):**
   - Smoke Test 1: `ext_worker_run.py` -> `devin` default (`fusion` = `Astra 6.2` + `SWE 2.1`) on a tiny read-only prompt (e.g., verify a 5-line arithmetic/file check in `/tmp` or a tiny scratch file, returning exact JSON/verdict).
   - Smoke Test 2: `ext_worker_run.py` -> `devin` explicit `swe-2-1-high` (unlimited coding worker) on the same tiny check.
   - Verify BOTH return `RC=0`, non-empty exact output, zero hangs, and zero writes!
   - Also verify how to invoke `devin` in **write-enabled coding mode** (for non-audit engineering/Lean sprints) and document the exact verified command template in the receipt!
4. **Catalog Mistral `$100` API (`$0.00` GET `/v1/models` Only) & ToS Check:**
   - Perform a single `$0.00` `GET https://api.mistral.ai/v1/models` using `$HOME/Documents/aletheia/setup/chabi/mistral.txt` in-memory (NEVER printing the token!) to verify auth is live (`HTTP 200`) and list top reasoning/coding/math models (e.g., `mistral-large-*`, `codestral-*`, `devstral-*`, `magistral-*`, `ministral-*`).
   - Briefly note Mistral API terms regarding output ownership/public datasets (or flag to verify ToS before any public HF dataset upload).
5. **Update Plugin Docs & `SOP-12` Ledgers:**
   - Update `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (`<24,000 B`!! Verify exact `wc -c`), `profiles/council-router.md`, and `QUICK_REFERENCE.md` (add Devin `fusion`/`gpt-6.2-astra`/`swe-2.1` as Grok replacement + Mistral `$100` 30d API + doubled Vibe account).
   - Update `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, credit ledger (find exact credit file referenced by `reanchor_receipt.py`!), and append timestamped `SOP-12` Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. **Verify Everything:**
   - Run `3x -I -B` unit tests for `ext_worker_run.py` / plugin tests (add non-vacuous unit tests for Devin CLI args + `H4` Claude block + `gpt-*-luna` block!).
   - Run `agy plugin validate --strict` (`RC=0`) and `audit-check` (Rule 11 CLI).

## Deliverables
1. Write receipt `$HOME/Projects/expedition/scratch/DEVIN_MISTRAL_WIRING_RECEIPT.md` containing:
   - Exact verified `devin` RO audit & write-mode command templates (`fusion` + `swe-2-1-high`/`xhigh`), smoke test latencies & RCs;
   - Mistral `/v1/models` HTTP 200 status + top model IDs (`0` key bytes leaked);
   - Exact `AGENTS.md` byte count (`<24,000 B`) + SHA-256s of all updated files + validation RCs.
2. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with exact `devin` flags, smoke test results, Mistral HTTP 200 model summary, `AGENTS.md` byte size, receipt path + SHA-256, and call `swarm_wait`.
