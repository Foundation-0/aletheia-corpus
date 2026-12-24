set -euo pipefail
repo=$1
cd "$C/$repo"
if [ "$repo" = fractals ]; then branch="$FB"; path="$F"; else branch="$PB"; path="$P"; fi
test "$(git branch --show-current)" = "$branch"
test "$(git rev-parse origin/main)" = "$(git ls-remote --heads origin main | cut -f1)"
test -z "$(git ls-remote --heads origin "$branch")"
gh pr list -R "Foundation-0/$repo" --state open --limit 200 --json number,headRefName,files > "$W/$repo-prepush.json"
python3 -I -B - "$W/$repo-prepush.json" "$branch" "$path" <<'PY'
import sys,json
for p in json.load(open(sys.argv[1])):
    if p['headRefName']==sys.argv[2] or any(f['path'].startswith(sys.argv[3]) for f in p['files']):
        raise ValueError('PR overlap')
PY
if [ "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)" ]; then
    git commit -F "$W/$repo-title.txt"
fi
python3 -I -B "$W/audit.py" "$repo" | tee "$W/$repo-audit.txt"
git log -1 --format='%H%n%P%n%an <%ae>%n%s' | tee "$W/$repo-commit.txt"
git push --force-with-lease="refs/heads/$branch:" origin "HEAD:refs/heads/$branch"
gh pr create -R "Foundation-0/$repo" --head "$branch" --base main --title "$(cat "$W/$repo-title.txt")" --body-file "$W/$repo-pr.md" | tee "$W/$repo-url.txt"
