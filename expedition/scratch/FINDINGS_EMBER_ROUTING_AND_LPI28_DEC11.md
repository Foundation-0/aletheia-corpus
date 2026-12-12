# Findings: Meta Ember 1.1 / Wonder Full Routing, LPI-28 & HALO Audit (2026-12-11)
- **Scope & Privacy:** Strictly anonymized (H4: 0 Claude on RL/quant/WSP; 0 client/builder/pricing strings or raw home paths).

## 1. Meta Ember 1.1 (FREE<=2026-12-15) & Wonder Full Routing
- **Working Slugs & 1-Prompt Smoke (`<=60s`, JSON ok):**
  - `muse`: `muse-ember-1.1` (RO `--no-session-log` fixed in `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`; `5.2s` live RO / 3x `-I` dry-run PASS) & `muse-wonder-full-1.0` (`0%` used, weekly reset `~2d 3h`, `4.21s` live).
  - `opencode`: `opencode/muse-ember-1.1-free` (`cost=0`, `3.52s` live, also on `opencode-go`).
  - `commandcode`: `meta/muse-ember-1.1` (`3.42s` live despite stale Dec-08 local catalog).
  - `hermes`: OpenRouter `meta/muse-ember-1.1:free` (`--provider openrouter`, `24.46s`) or Meta API (`--provider custom --base-url https://api.meta.ai/v1 -m muse-ember-1.1`, `14.07s`; Nous `404`; no `--run-budget` with `--safe-mode`).
  - Meta API: `https://api.meta.ai/v1` `muse-ember-1.1` (`200 OK`, `1.30s`); `muse-wonder-full-1.0` `404` (CLI-only). `vibe`/`qwen`/`devin` omit both.
- **Plugin Parity & Hygiene:** `model_pareto_db.json` (`27` models, `11,604 B < 16,384 B`), `QUICK_REFERENCE.md`, `AGENTS.md` (**`23,924 B < 24,000 B`**); `3x -I` parity PASS on `select_pareto_model.py` (`17/17`, `18` lines), `ext_worker_run.py` (`route=PASS h4=PASS`), `test_deterministic_guards.py` (`8/8 OK`); `agy plugin validate` PASS; `audit-check` `PASS` (`87` files).

## 2. LPI-28 Preregistration & Epistemic Hygiene (SOP-12)
- **Artifacts (Anonymized):** `verification/prereg/PREREG_LPI28_BLUEPRINT_VCSG_DEC11.json` (`sha256:1579e74847809751e8c31735d5a4c00d45c41d7385270a2adfde99a91ed47cef`), `cartography/PI_INBOX.jsonl` (`30` recs), `PI_IDEAS_LEDGER.md` (`28` LPI threads), `EXPERIMENTATION_QUEUE.md` (Rank 23 `EXP-LPI28-BLUEPRINT-VCSG-COMPACT-MODEL`, `EV/cost 39/1`), `verification/AUDIT_LOG.md`.
- **Gates PASS:** `epistemic_health_check.py` -> `HEALTHY` (`alert_count=0`, `K-07..K-11 PASS`, `K-09=19/25` open <= 25); `0` leaks/safety findings on all touched `expedition` files.

## 3. HALO Competition Track Fit (Cutoff 2026-12-13 23:59 PT) & Credit Map
- **HALO Track Verdict: NO-GO for client/non-Halo `LPI-28`; `ft-hf` open ONLY for pure synthetic public baseline.**
  - `halo-private/README.md:108` & `AGENTS.md:204`: non-Halo custom models/apps CANNOT win; `partner_tracks` are best-use prizes inside Halo `opt-*`/`ft-*` runs only.
  - `AGENTS.md:135-138`: `ft-*` MUST publish all code, FULL HF train+eval data, & weights + AWS from-scratch retrain -> hard privacy disqualifier for real client data.
  - `ft-hf` is the lone unclaimed `ft-*` branch (`0` vs `9/9` staged in `ahrazzle/halo-private`; `1/track` fills `ft-gemma`/`ft-meta`), valid only for 100% synthetic `Qwen3-0.6B/1.7B/4B` HF SFT (avoid PP on tied `0.6B-4B`) after Gates 1-2.
- **Unused Cloud Credits, Live Modal Reconciliation & Privacy/ToS Constraints (H4):**
  - `Modal (ahraz-arifuddin)`: live `modal billing report` Dec 03-11 = `$266.1490` (`$136.7109` Dec 11) vs `$242` grants -> effective `~$0` credit buffer (`MINDMAP_DEC11 ~$4.37` predated final `+$28.49` Dec-11 billing); `0` active apps; `mlabs` `$34.75` Dec-03 / `0` active; expires `none`; **FREEZE**.
  - `HF Jobs`: `~$121.14` + `300/300` ZeroGPU (expires `none`, `hf:ahrazzle`). Hub jobs OK for synthetic/private weights (`0` client pricing); HALO reqs public; ZeroGPU public-Spaces only.
  - `NVIDIA Brev (aska)`: `~$85.53` (expires `none`, `0` active). Dedicated GPU SSH (`RTX PRO 6000`/`H200`), teardown post-run; cleared/synthetic workloads only.
  - `Baseten`: `~$99.99` (expires `none`, `active_sandboxes=0`). gVisor sandboxes live; Truss needs card; `training_projects` GPU `[]`; `0` commodity LLM.
  - `Nebius`: `$25.00` AI Cloud (`B300`, blocked on OAuth/SA key) + `~$117.98` TF (expires `none`; `0` client PDFs off-host).
  - `Daytona`: `$300.00` (`$0` spent, expires `none`; blocked on host `daytona[v0-sdk]` + `DAYTONA_API_KEY`). Check sponsor retention ToS before non-public data.
  - `White Circle HALO`: `$500` promo **exp `2026-12-13 23:59 PT`** (policy API only, not GPU/LLM); OpenRouter `$15` exp `2027-01-02`; Mistral `$100` exp `2027-01-04` (check commercial ToS pre-HF).
