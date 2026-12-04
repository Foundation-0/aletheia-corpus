# Worker Brief: `kaizen63-baseten` (Post-Compaction Re-Anchor Upgrade Kaizen #63 + Live Baseten `$100` Probe)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. STRICT SECRET HYGIENE: NEVER print, echo, log, or write any API key/token/secret from `$HOME/chabi/` or env vars anywhere (read strictly in-memory `utf-8-sig` in Python only; ZERO raw curl headers in logs).

## Task 1 — Post-Compaction Re-Entry Upgrade (`Kaizen #63`)
Inspect `$HOME/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py` and the post-compaction PreInvocation hook under `$HOME/.gemini/config/plugins/aletheia-research/hooks/`.
Back up any files before modifying (rollback on any test/validation failure!).
Upgrade `reanchor_receipt.py` so a single Turn-1 run finishes in `<10s` and prints `<=22` compact lines (`<=160` chars/line, `<3,200 B` total) covering:
1. Ledger SHA-256 prefixes (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`) + `AGENTS.md` byte count & headroom vs `24,000 B`.
2. Host Guard status (`MemAvailable`, local GPU MiB/util, active `heavy_model_loader.lock` holder if any).
3. `aletheia diagnose` status + **1-line compact root-cause snippet** for any flagged `CS-*` code (inspect why `CS-05,CS-10,CS-12` fired just now and report whether they are real open ledger items or stale-pattern noise; do NOT weaken real checks!).
4. **Live Swarm Roster & Board Head auto-discovery:** locate the real swarm state files under `$HOME/.gemini/antigravity-cli/brain/` (for the active conversation ID passed via `--conv-id` or auto-detected by most-recent `swarm` directory!) and print 1 crisp line: `swarm: head=#<N> active=<K> [name1, name2, ...]` (filtering out `killed==true` and never dumping >200 B!).
5. **Active Repo Pulse (optional `--no-net` skip, default fast `<=3s`):** local HEAD short SHA + dirty flag for `wc-opti`, `wc-spec`, `wc-showcase`, `aletheia-corpus`, `transverse-interp` + open PR count via a single batched/fast `gh` call if available (graceful fallback on timeout).
6. **Compute-Credit Runway & Expiry Alarm:** read non-secret `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` and print 1 compact line highlighting live credits and any credit expiring within `<=7` days (e.g., `Meta $100 exp 2026-12-09`).
7. **Compact PreInvocation Hook Text:** check the post-compaction hook script that injects `[aletheia-research post-compaction re-anchor]`. Tighten its verbose ~2.4 KB wall of text into a crisp `<750 B` directive pointing directly to `reanchor_receipt.py` + `read_board(limit<=2)` + `SOP-6/8/17/20/21` (preserving EVERY behavioral invariant, zero rule weakening!).
8. Validate ALL plugin changes:
   - `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `reanchor_receipt.py` + unit tests (zero bare `assert`s)
   - `agy plugin validate --strict` on `$HOME/.gemini/config/plugins/aletheia-research`
   - Run existing plugin `pytest` suite (`$HOME/.gemini/config/plugins/aletheia-research`)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <changed_files> --safety-scan` (`0` findings, `0` host paths)
   - Append concise **Kaizen #63** card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.

## Task 2 — Non-Secret `cartography/COMPUTE_CREDITS.md` + Live Baseten `$100` Capability Probe
1. Find the Baseten token file inside `$HOME/chabi/` (filenames only — NEVER print contents!). Also list non-secret provider filenames in `$HOME/chabi/` only as opaque labels if helpful (NEVER store key material!).
2. In an isolated Python script (read token strictly in-memory `utf-8-sig`, never print headers/token!), probe Baseten's live API endpoints:
   - Account / model API catalog (e.g. `https://inference.baseten.co/v1/models` and `https://api.baseten.co/v1/models` — check official Baseten Model APIs / REST deployments endpoints with `Authorization: Api-Key <key>` and `Bearer <key>` as appropriate).
   - Verify live auth (`HTTP 200`), enumerate available serverless Model APIs (especially **open-weights frontier models** like DeepSeek, Qwen, Gemma, Llama, Kimi, GLM, Mistral — NO Claude models per `H4`!) and check whether dedicated Truss/GPU deployment API (`api.baseten.co/v1/models`) is authorized on the `$100` credit!
   - Do NOT burn more than `$0.01` (prefer free `GET /models` metadata calls; at most ONE tiny `max_tokens=4` sanity completion if needed to confirm live credit billing works!).
3. Write `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (ZERO secrets, ZERO host paths — use `$HOME/chabi/<filename>` only!) tracking:
   - **Baseten (`$100` LIVE `2026-12-03`):** verified auth status, live serverless Model API catalog + dedicated GPU/Truss capability + recommended highest-EV uses for HALO (`wc-spec` Stage-5 data synth / parallel verification / `wc-opti` evals!).
   - **Nebius:** `~$117.98` Token Factory + `$25` AI Cloud (`B300` burst untouched).
   - **Modal (`mlabs`):** `~$38.90` left of `$60` 24h runway (before R05 deductions; `$170+` incoming).
   - **Meta:** `$100` (**URGENT EXPIRY: 2026-12-09 15:00 PST!**).
   - **OpenRouter (`$15`), Firecrawl (`11,400 cr`), Mistral (`$100 + 2mo Pro`), Lovable (`100 cr`), HF (`150 cr` pending)**.
4. Run `audit-check` `--safety-scan` on `COMPUTE_CREDITS.md` & `scratch/KAIZEN_63_BASETEN_RECEIPT.md` (`0` secrets, `0` host paths).

## Done Criteria & Handoff (`SOP-17`)
Write full receipt to `$HOME/Projects/expedition/scratch/KAIZEN_63_BASETEN_RECEIPT.md`.
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: `reanchor_receipt.py` test result + hook byte reduction, `CS-05/10/12` diagnosis, Baseten `$100` live auth + top available models/GPU capabilities, `COMPUTE_CREDITS.md` + `agy plugin validate --strict` + `audit-check` status, and receipt SHA-256. End final turn with `post_message` + `swarm_wait`.
