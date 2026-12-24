# Task: Audit Cloud Compute (incl. Remaining WhiteCircle Hackathon Credits), Cloud Agents, and `opencode` `hy4.1-flash`

The PI has explicitly authorized FULL use of cloud agents AND remaining cloud compute from the WhiteCircle hackathon to run our GPU/research strikes in parallel (so we don't bottleneck on our single laptop RTX 3080).

## Part 1: Inventory Cloud Compute & Cloud Agents (ZERO SECRETS PRINTED!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` and find our earlier cloud-agents report (`rg -l "cloud agent|modal|brev|whitecircle|runpod|vast|nebius" [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ [REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/ | head -n 30`).
2. Check which cloud GPU/compute CLIs are installed and authenticated locally (NEVER print API keys, tokens, or secrets — only account status, remaining balance/credits, available GPU types, and ready/blocked status!):
   - e.g. `modal`, `brev`, `gcloud`, `aws`, `runpodctl`, `prime`, `vastai`, `gh`, `hf`, `devin`, `commandcode cloud`, `codex`, `claude`, etc.
   - Check specifically what **WhiteCircle hackathon** cloud compute / credits remain (e.g., Modal, Brev, GCP, RunPod, Lambda, Nebius, HF Jobs, etc.) and whether we can immediately launch a live GPU test job (`python3 -c "import torch; print(torch.cuda.get_device_name(0))"`) on them!
   - Check exact non-interactive CLI commands to launch **cloud agents** (`commandcode cloud`, `devin`, `codex cloud`, `claude` cloud if non-ML, etc.) from our earlier cloud-agents report.

## Part 2: Diagnose `opencode` `hy4.1-flash` & Upgrade Method
The PI notes: *"opencode go hy4.1 flash shows up for me in the opencode cli so thats weird. i cant update it though bc it says installation method not detected."*
1. Check `which -a opencode`, `opencode --version`, `mise ls opencode`, `mise ls-remote opencode | tail -n 10`, and `~/.config/opencode/` / `~/.local/share/opencode/` (NO secrets printed!).
2. Run `opencode models 2>&1 | grep -iE "hy|hunyuan|4\.1|flash"` AND inspect how `opencode` lists `opencode-go` models (maybe there is a second `opencode` binary, a provider refresh, or a different model slug like `opencode-go/hy4.1-flash` vs `opencode-go/hy4-1-flash` vs `opencode/hy4.1-flash`!).
3. Run a real 1-shot smoke test on whatever `hy4.1` slug works in `opencode`, AND if working, update `ext_worker_run.py` (`OPENCODE_GO_*` allowlist) + `model_pareto_db.json` so `opencode` Priority 2 works cleanly!
4. Document the exact safe command to update `opencode` (e.g., `mise upgrade opencode` or `mise install opencode@latest`, without breaking active sessions).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CLOUD_AND_OPENCODE_AUDIT.md` (`<= 45 lines`, zero secrets!) with:
- Exact table of ready cloud GPU providers (incl. remaining WhiteCircle hackathon credits, GPU types, launch command template, live readiness `READY`/`BLOCKED`).
- Exact table of ready cloud agent CLIs (launch syntax, H4 ML eligibility, limits).
- Exact `opencode` `hy4.1-flash` diagnosis + working slug (if found) + safe `mise` upgrade command.
