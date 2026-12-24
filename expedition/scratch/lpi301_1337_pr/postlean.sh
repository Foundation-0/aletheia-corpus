set -eu
bash preflight.sh
python3 -I -B verify_live.py m "$(cat murl)"
sed -i "s|COMPANION|$(cat murl)|" ubody.md
grep -Fq "$(cat murl)" ubody.md
python3 -I -B ../../scripts/verify_apros_gate.py --dupes utitle.md ubody.md
python3 -I -B audit.py wt_1337 utitle.md ubody.md
gh repo sync ahrazzle/solved-conjectures --branch main --source 1337isnot1337/solved-conjectures
branch=$(git -C wt_1337 branch --show-current)
git -C wt_1337 push https://github.com/ahrazzle/solved-conjectures.git HEAD:refs/heads/"$branch"
gh pr create --repo 1337isnot1337/solved-conjectures --head "ahrazzle:$branch" --base main --title "$(cat utitle.md)" --body-file ubody.md >uurl
cat uurl
python3 -I -B verify_live.py u "$(cat uurl)"
