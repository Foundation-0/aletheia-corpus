# Brief: Approved Housekeeping Wave (Infra Hygiene + Velocity-Engine/Corpus Sync + Close `math0#323`)

Working directory: `$HOME/Projects/expedition`
PI explicitly approved ALL items below (`LPI-324/325` housekeeping confirmation).

## Tasks (Execute cleanly, verify every item, zero shortcuts)
1. **Fix `scripts/kaizen_mechanical_sync.py:64-75`** (in `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` — check if symlinked to `publish/aletheia-s168-velocity-engine` or canonical plugin path and keep both in sync):
   - Add `Foundation-0/exact-obstructions`, `Foundation-0/counterfactual-harness`, `Foundation-0/continuum`, and `aletheia-s168-velocity-engine` to `REPOS` tracking.
   - Emit per-repo `dirty_files` counts in the manifest/summary so dirty checkouts and PR reviews on new repos are never blind.
2. **Fix `scripts/ext_worker_run.py`:**
   - Pass `--format stream-json` for `hermes` CLI invocations (verify first with `hermes chat --help` or `hermes --help` that the flag is accepted cleanly on `v0.23.6`! If the flag name differs, use the exact supported JSON/stream flag or parse Hermes session DB/stdout cleanly so `atif_telemetry.jsonl` stops logging `null` tokens/steps).
   - Replace deprecated Codex `-c model_reasoning_effort=...` with `--effort ...` ONLY after confirming via `codex exec --help` that `--effort` is accepted cleanly on installed Codex `0.177.1`.
   - Run `python3 -I -B scripts/select_pareto_model.py --selftest` and plugin/engine test suites in 3 R4 modes to verify `0` regressions.
3. **Clean minor hygiene items:**
   - Copy `~/.hermes/cache/scratch/quad_rope_decay_cpu.py` (if present; check first) into `$HOME/Projects/expedition/scratch/sprint_dec24/strike_quad_ridge_xor/` and remove the hardcoded `[REDACTED_SECRET:unix_home_path]/` path in `scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md:3`.
   - Remove the dead `zai-glm-5-3-flash-vibe-free` alias in `~/.vibe/config.toml` (inspect lines 1-20 first, preserve valid config).
4. **Update Ledgers & Seed SQLite Claim Ledger:**
   - Update `cartography/PI_INBOX.jsonl` and `cartography/PI_IDEAS_LEDGER.md` so completed rows `LPI-316..323` and `LPI-326` reflect `DONE` / verified receipts (with exact PR URLs and file paths), `LPI-324` reflects `PARTIAL` (with `LPI-324b` async GPU follow-up), and `LPI-325` reflects `ACTIVE` (P0 rotation fix in flight + `mpai17/ankhdjet` collaborator share approved).
   - Initialize `cartography/claim_ledger.sqlite` using the canonical `claim_ledger.py` schema and seed it from our verified Dec 24 receipts (`weft#528`, `exact-obstructions#1`, `counterfactual-harness#1`, `Paired-RoPE Hermitian Lift`, `LPI-322`, `LPI-323`, `LPI-324`, `LPI-326`). Run `runtime_doctor.py claims` to verify nonzero tables & rows.
5. **Close `Foundation-0/math0#323` (Superseded by `Foundation-0/exact-obstructions#1`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Post a crisp `apros`-compliant comment on `Foundation-0/math0#323` (`0` em dashes, `0` internal IDs, `0` host paths, `0` model names) explaining that the `ExactMatrix`, `SchurEig`, and `Chirality` formalizations have graduated into the dedicated standalone repo `Foundation-0/exact-obstructions#1` (alongside `Sos2Sat`, 397 Zero-Mathlib Lean 4 theorems, green CI) and close PR `#323` cleanly.
6. **Commit & Push `aletheia-s168-velocity-engine` and `aletheia-corpus`:**
   - Check git status / remote divergence in `publish/aletheia-s168-velocity-engine` (`ahead 2, behind 53` was reported — inspect carefully! Do NOT force-push `main`; create a clean feature branch from up-to-date `origin/main` or push to a branch & open a PR if `main` is branch-protected, preserving all Opus 5.6 Pass 2 upgrades + today's sync/ext_worker_run fixes!). Verify `317/317` engine tests & `190/190` plugin tests & `agy plugin validate --strict` `rc=0`.
   - Run `kaizen_mechanical_sync.py --full-verify` (or corpus compiler with `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets) and commit + push `publish/aletheia-corpus` cleanly (via PR or branch per repo protection).
7. Write a compact `<= 25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_HOUSEKEEPING_WAVE.md`.
