set -eu
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --strict --dupes --check-code "$@"
rc=0
grep -inE '—| – | -- |&mdash|textemdash|once this ships|when this merges|if this one lands|should be closed|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|/home/|/Users/|Strike[ _-]?[0-9]|Wave[ _-]?[0-9]|LPI-|SOP-|K-0|AUDIT-|EXP-|CODEX|CLAUDE|OPENAI|GEMINI|ANTHROPIC|NVIDIA|GPT-|__pycache__|hf_[A-Za-z0-9]{20}|gh[pousr]_[A-Za-z0-9]{20}|github_pat_|sk-(proj-)?[A-Za-z0-9_-]{20}|AKIA[0-9A-Z]{16}' "$@" scan.cuh bench.cu verify.py score.py check.sh receipts/* || rc=$?
test "$rc" = 1
test -z "$(find . -name __pycache__ -o -name '*.pyc')"
