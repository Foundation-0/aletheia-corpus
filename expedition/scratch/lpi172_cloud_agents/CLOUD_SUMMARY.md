# LPI-172 Cloud Agent Audit — Summary (READ-ONLY; no jobs started, no secrets printed)
## Inventory
10/12 installed: codex, claude, vibe, hermes, devin, qwen, opencode, commandcode, muse, agy.
NOT installed: gemini, jules. Compute CLIs: hf, modal (FROZEN), brev, gcloud.
## Cloud/remote modes (verified via --help + read-only probes)
- claude: `--cloud`, `--environment`, `--remote-control`, `--teleport`, `ultrareview` — all
  Anthropic-hosted => H4 VIOLATION on RL/ML/Inference/WSP.
- devin: `--cloud`, `cloud drs` (sandbox-create/run/build), `ssh` — only verified off-host shell
  (Lean 4/Py possible); DRS authenticated.
- agy: `--remote-agent` (Google-hosted), `--remote-control` — account has Claude+GPT => H4 risk.
- commandcode: `cloud list|status|stop` (live: no sessions); creation not CLI-exposed.
- codex: NO cloud subcommand; `remote-control`/`--remote` = local compute. Headless: `codex exec`.
- opencode: `machine` workers DISABLED. qwen: `batch` = off-host inference only.
- hermes: no compute cloud. vibe, muse: fully local.
## Cheat sheet (headless cloud / off-host exec / branch / H4)
- claude: ultrareview / yes / yes / NO.  devin: yes / YES / DRS repo / pin only.
- agy: yes / unverified / no / Gemini pin.  codex: no / no / no / YES.
- qwen: batch / no / PR flows / YES.  opencode: no / no / no / YES.  commandcode: unverified.
- hermes/vibe/muse: local only / no / no / YES (pinned).
## Credits vs extra billing
- $0 marginal: codex Max 20x; vibe; hermes Nous; devin Max; opencode Go; muse Ember (<= 2026-12-15).
- Extra billing: ALL claude cloud modes; devin sandbox/build; qwen DashScope; agy quota.
- Off-host pools: HF Jobs ~$121.16 (H200 $5/hr); Daytona ~$299.60 CPU; Baseten ~$99.99;
  Brev ~$14.18; Modal FROZEN; Nebius $25 B300 locked.
## Bottom line
Only devin gives verified headless off-host execution, H4-safe only with pinned models. Every
claude cloud mode breaks H4 for RL/ML/Inference/WSP. All probes read-only; nothing started.
