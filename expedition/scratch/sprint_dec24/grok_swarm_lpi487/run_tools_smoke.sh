#!/bin/bash
set -e
REPO=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/grok_swarm_repo
SM=/tmp/grok_swarm_tools_smoke
rm -rf "$SM"
mkdir -p "$SM/project" "$SM/state"
export PATH="$REPO/bin:$PATH"
export GROK_SWARM_HOME="$SM/state"

grok-swarm init --swarm tools --workdir "$SM/project" --title "Tools mode smoke" --max-concurrent 1

grok-swarm add --swarm tools --name writer --model grok-4.7-build-fast --thinking low \
  --tools-mode full --tool-turns 8 --time-limit 420 \
  --brief 'Create a file named check_tool.py in the current workspace directory. It must print exactly TOOL_EXEC_OK=42 when run with python3. Run python3 check_tool.py and confirm the output shows TOOL_EXEC_OK=42. Then reply with exactly this one line and nothing else: @verifier verified TOOL_EXEC_OK=42 in check_tool.py'

grok-swarm add --swarm tools --name verifier --model grok-4.7-build-fast --thinking low \
  --tools-mode full --tool-turns 8 --time-limit 420 \
  --brief 'Read the file check_tool.py in the current workspace directory, run python3 check_tool.py, and confirm it prints TOOL_EXEC_OK=42. Then reply with exactly this one line and nothing else: [done] @coordinator TOOLS_FULL_VERIFIED'

grok-swarm run --swarm tools --timeout 900 --max-wakes 8 --min-mem-gib 0 --max-load1 100000

grok-swarm export --swarm tools --out "$SM/export.json"
grok-swarm read --swarm tools --json > "$SM/read.json"
echo SMOKE_SCRIPT_DONE