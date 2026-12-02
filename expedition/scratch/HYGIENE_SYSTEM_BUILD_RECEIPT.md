# HYGIENE_SYSTEM_BUILD_RECEIPT — aletheia-hygiene-v1 finished+audited 2026-12-01 (single non-Claude agent, no subagents)
FILES sha256[:12]: hooks.json=dc0c30f1fb5c hygiene_policy.json=427275d8eb70 hygiene_core.py=6c0ecf091a29 _core_loader.py=98f34d003a98
  context_hygiene_pre.py=bd6403bcaddd context_hygiene_post.py=0609e6594faa context_hygiene_reset.py=c0956b177984 HYGIENE.md=1b8764143959
  ext_worker_run.py=59074906c1be reanchor_receipt.py=5bc544abaa0a test_context_hygiene.py=7689208bdc8d · rules/AGENTS.md=23830B (<24000)
HOOKS WIRED: PreToolUse[read_file,run_command,search_web,read_board]→pre · PostToolUse[read_file,run_command,read_board]→post · PreInvocation→reset (turn/compaction reset; agy has no UserPromptSubmit event)
TESTS 3x -I: `-I -B`=54 OK · `-I -O -B`=54 OK · `-I -B -W error`=54 OK (0 failures / 0 errors each)
agy plugin validate --strict: PASS — 0 errors, 0 warnings (skills1 · rules1 · hooks2)
aletheia audit-check --safety-scan ×8 new .py: all passed=True, 0 home-leaks / 0 bare-asserts / 0 syntax / 0 safety-findings / 0 pycache
SMOKE: reanchor 8L/489B (≤15L/1500B) · ext_worker --help rc0 · dry-run qwen-quant PASS / claude-UI PASS / claude-quant rc3 H4-block / --scope systems PASS
FIX1 deny-visibility: read_board clean path {}→explicit allow; run_hook now guarantees a known decision + non-empty deny reason (agy blank-denies on {}/unknown decision)
FIX2 anti-lockout: PreToolUse re-wired (was left unwired after the live blank-deny incident); write_file/edit_file PROMPT_/BRIEF_ never gated; ext_worker_run/reanchor/host_guard --status/hyprctl/grim/pkill -x/aletheion-* allowlisted+uncounted; worker sessions exempt H1/H2/H3
FIX3 turn-reset: PreInvocation zeroes turn_inspections/turn_bytes on new USER_INPUT/lastUserInput; allowlisted worker launches consume 0 budget (verified)
FIX4 H4: claude-on-ML/RL/quant/inference fail-closed (rc3, unverifiable prompt blocked); claude UI/systems/pure-Lean + qwen/vibe/muse-on-ML allowed; ALETHEIA-SCOPE/--scope opt-out
FIX5 fail-safe: import/load-time crash guard added to all 3 hooks (root cause of the live blank-deny) + run_hook crash→hook_errors.log+fail-open; dropped unused typing import (~9ms) & dup import os; latency test made load-robust (overhead vs same-run bare baseline)
