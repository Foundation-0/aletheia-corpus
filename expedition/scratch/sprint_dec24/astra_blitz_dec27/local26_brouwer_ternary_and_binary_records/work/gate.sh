set -eu
for file in deliverable/*.md; do
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$file" --dupes --strict
done
