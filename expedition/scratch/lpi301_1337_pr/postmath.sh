set -eu
bash preflight.sh
python3 -I -B ../../scripts/verify_apros_gate.py --dupes mtitle.md mbody.md
python3 -I -B audit.py wt_math0 mtitle.md mbody.md
branch=$(git -C wt_math0 branch --show-current)
git -C wt_math0 push origin HEAD:refs/heads/"$branch"
gh pr create --repo Foundation-0/math0 --head "$branch" --base main --title "$(cat mtitle.md)" --body-file mbody.md >murl
cat murl
python3 -I -B verify_live.py m "$(cat murl)"
