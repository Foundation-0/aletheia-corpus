#!/bin/bash
set -euo pipefail
for f in "$@"; do
  python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$f" --dupes --strict
  if grep -Ein '(/home/|/Users/|\b(ASTRA|W18|W19|LPI|SOP|EXP-Q|AUDIT|CS-[0-9]|EIM|BLITZ|LOCAL5|NANO|KG-|PRQ-|GPT|ChatGPT|OpenAI|Codex|Claude|Anthropic|Opus|Nebius|Gemini|DeepSeek|Google|NVIDIA|AMD|Apple|Microsoft|Meta|xAI|Llama|Grok|Mistral|Hugging[ -]?Face|Qwen)\b)' "$f"; then exit 1; else test "$?" -eq 1; fi
done
