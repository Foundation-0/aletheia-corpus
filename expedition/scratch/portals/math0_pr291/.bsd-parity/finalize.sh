set -eu
bash compile.sh GlobalParityConjectureDraft
"$HOME/.local/bin/leanchecker" -v GlobalParityConjectureDraft > GlobalParityConjectureDraft.leanchecker.log 2>&1 && result=0 || result=$?
echo "$result" > GlobalParityConjectureDraft.leanchecker.rc
cat GlobalParityConjectureDraft.leanchecker.log
python3 verify.py
git -C "$R" status --short > status.after
cmp status.before status.after
git -C "$R" rev-parse HEAD > commit.after
cmp commit.before commit.after
exit "$result"
