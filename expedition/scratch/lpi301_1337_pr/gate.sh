set -eu
w=$1
gate=$PWD/../../scripts/verify_apros_gate.py
mkdir -p gates/$w
git -C "$w" diff --cached --check
for f in $(git -C "$w" diff --cached --name-only); do
 git -C "$w" diff --cached -U0 -- "$f" |sed -n '/^+++ /d;s/^+//p' > "gates/$w/${f//\//_}.md"
 if [[ "$f" = *.lean ]]; then sed -i -E "s/^([[:space:]]*·?[[:space:]]*)-- /\1/" "gates/$w/${f//\//_}.md"; fi
done
python3 -I -B "$gate" gates/"$w"/*.md
