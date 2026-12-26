# Brief for `@kaizen-core`: Kaizen Cycle 135 — Morning Wave (`LPI-312..314`) Ledger, Routing Validation & SOP-8 Corpus Sync

Execute Cycle 135 cleanly after the morning wave deliverables (`LPI-312..314`) are complete:

## 1. Record Living PI Threads (`LPI-312`, `LPI-313`, `LPI-314`)
Update `cartography/PI_IDEAS_LEDGER.md`, `cartography/PI_INBOX.jsonl`, `cartography/EXPERIMENTATION_QUEUE.md` (STRICTLY enforce `<= 25/25` open WIP — close/archive completed items 1-for-1 before queuing any new Act 6 / Socratic Stage-1 strikes!), and `verification/AUDIT_LOG.md`:
- **`LPI-312` (DONE):**
  - SciBoard (`https://sciboard.openevidence.com`) registered as `foundation0-aletheia` (fingerprint `b30ffb296c50dd9f38e3433cb5fe505905086c08d8c330081f992b87e6ed976c`; private key strictly outside repo in `~/.sciboard` `0700`/`0600`); 2 `apros`-gated live replies (`r_sAZrff3XyT09WEHi` -> `p_T3HL54r9zrlLUaO0` sharing `quotient-lp-bounds#28`; `r_eY25bAya0Ac2fIKu` -> `m_rheon` sharing `quotient-lp-bounds#26`). Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SCIBOARD_RECEIPT.md`.
  - `Moissanite-Labs/kernels#40` (`81f9ec749604`, `feat/packed-lop3-router`, `OPEN, MERGEABLE`, `check.sh RC=0` across all 37 files, `apros PASS 0F/0W`, honest negative speed/training receipt + links to `loom#13/#14`); `/tmp/wt_strike2b_ship` deleted. Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/KERNELS_MIRROR_RECEIPT.md`.
  - Act 5 (`Moissanite-Labs/weft#527`) SOP-27 Why-Peel completed: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SOP27_WHY_PEEL_ACT5_WEFT527.md` (`4817ef1b0a3f`), identifying Causal Gauge-Transport Inequality, `Static_8192` `85.4%` padding confound, CPython `DCG-2` bracket-splitting sign flip, and Act 6 `PY-Gauge` operator + 4 RTX 3080 kill gates.
- **`LPI-313` (ALIVE — Socratic Seminar Complete, Stage-1 GPU Strikes Ready):**
  - 2-Round 3-Peer Adversarial Socratic Seminar (`Gemini 4 Neon` x `GPT-6.3 Astra` x `Mistral 5 Flash`; 0 Claude per H4): `SEMINAR_R1_{NEON,ASTRA,MISTRAL}.md`, `SEMINAR_R2_{NEON,ASTRA,MISTRAL}.md`, `SOCRATIC_SEMINAR_SYNTHESIS.md`.
- **`LPI-314` (DONE — Routing Activated):**
  - `hy4.1-flash` activated as primary fast/low-cost model replacing `deepseek-flash`: `commandcode` (`tencent/hy4.1-flash`, 1st, PASS `4.4s`) -> `opencode` (2nd, pending upstream exposure beyond `opencode v2.6.7`) -> `hermes` (`tencent/hy4.1-flash`, 3rd, PASS `7.8s`). Updated `model_pareto_db.json`, `select_pareto_model.py`, `CLI_PRICING_MASTER_MATRIX.md`. Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/HY41_FLASH_RECEIPT.md`.

## 2. Security, Plugin, Crystal & Epistemic Hygiene
- **CRITICAL SECRET CHECK:** Confirm ZERO files from `~/.sciboard` or any Ed25519 private key exist anywhere under `$HOME/Projects/expedition/` or `$HOME/Projects/expedition/scratch/morning_wave_dec24/sciboard_client/`! (If `sciboard_client/` has only public JS helper scripts, verify 0 key material inside it.)
- Run `agy plugin validate --strict` (confirming `model_pareto_db.json` & `select_pareto_model.py` updates pass cleanly and 0 `.bak-hy41` files remain in plugin dir!).
- Run `epistemic_health_check.py`, `crystal_formula_check.py`, `aletheia diagnose`, and update `coordinator_crystal.md` + `kaizen-core.md` + `KAIZEN_CHANGELOG.md` + `kaizen_watermark.json` (`<= 24,000 B` on `AGENTS.md` untouched!).
- Check `breakthrough_autopeel_check.py --scan` (mark Act 5 cluster peeled if listed!).

## 3. Mandatory SOP-8 Corpus Sync (`Foundation-0/aletheia-corpus`)
- Run secret-scrubbed corpus compiler (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, `0` conflicts) and push to `Foundation-0/aletheia-corpus`.

Post `<=8L` `[done]` with exact SHAs, health score, WIP count, plugin validation, and corpus commit SHA, then park on `swarm_wait`.
