#!/usr/bin/env bash
set -euo pipefail
cd "$W/deliverable"
for doc in README.md FINDINGS.md REPORT.md; do
  python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$doc" --dupes --strict
done
if grep -Ein '/home/|/Users/|W1[89]-|LPI-|SOP-|EXP-Q|AUDIT-|CS-[0-9]|OpenAI|Anthropic|Claude|Gemini|ChatGPT|GPT[- ]?[0-9]|Codex|Astra|Mistral|Google|Qwen|Nvidia|Microsoft|DeepSeek|Shahid|local8|sprint_dec24|portal_openai' README.md FINDINGS.md REPORT.md; then
  exit 1
fi
echo 'Additional path, identifier and name scan clean'
