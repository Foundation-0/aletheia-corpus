import datetime, pathlib
p = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md")
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
m = "LPI-273-POST-TOGGLE-CONTROL-20261221"
txt = p.read_text(encoding="utf-8")
if m not in txt:
    p.write_text(txt + (
        f"\n### [{ts}] {m} - Controlled Post-Toggle Verification After PI Disabled `claude.ai` Auto-Switch (`task-76059`)\n"
        "- **Verdict:** `FALSIFIED_HYPOTHESIS_WEB_TOGGLE_STOPS_CLI_FALLBACK` (`rc=0`, `scratch/lpi271_claude56/post_toggle_control/POST_TOGGLE_RESULTS.json`).\n"
        "- **Results (`claude -p --model claude-opus-5-6` after PI toggled OFF `switch models when message is flagged` in `claude.ai/settings`):**\n"
        "  - `POST_P1_GEOM_GREEN`: `pure=claude-opus-5-6` (`10.1s`, `opus-5-6:2`).\n"
        "  - `POST_P4_COLLATZ_AMBER` (1-turn): `pure=claude-opus-5-6` (`18.1s`, `opus-5-6:2`).\n"
        "  - `POST_P10_FP_WITT_AMBER` (1-turn): **`SILENT_FALLBACK_DETECTED`** (`22.8s`, `requested=claude-opus-5-6`, `served=claude-opus-5-5`, `first_line=8`, `rc=0`).\n"
        "- **Implication:** Disabling the web toggle does NOT stop silent model fallback in `claude -p` CLI (either web-chat-only or cached OAuth/CLI session policy). Our `ext_worker_run.py` telemetry (`claude_models:`) + `--fail-on-fallback` (`rc=4`) remains essential.\n"
    ), encoding="utf-8")
    print("LOGGED_POST_TOGGLE")
else:
    print("ALREADY_LOGGED")
