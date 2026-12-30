#!/bin/bash
set -euo pipefail
source env.sh
main=$(cat audit/final/head.txt)
git -C official diff --exit-code pin/main "$main" -- verify cli uv.lock > receipts/toolchain.diff
folder=".combined-${main:0:12}"
git -c advice.detachedHead=false clone -qs official "$folder"
cd "$folder"
git remote set-url --push origin disabled://local
git switch -qd "$main"
git update-ref refs/remotes/pin/main "$main"
cp "$tmpbase"/official/verify/gf2_fast*.so verify/
for s in $(cat "$tmpbase/selection.txt");do
 patch="$tmpbase/patches/$s.patch"
 git apply --check "$patch"
 git apply --index "$patch"
 while read -r path;do cmp "$path" "$tmpbase/$path"; done < "$tmpbase/receipts/$s/paths.txt"
 echo "$s clean"
done
git diff --cached --check
test "$(git diff --cached --name-only |wc -l)" = 60
git -c user.name='Local verification' -c user.email='review@invalid.example' -c commit.gpgsign=false commit -qm 'Local compatibility test'
git rev-parse HEAD > "$tmpbase/receipts/full-live.commit"
echo "$main" > "$tmpbase/receipts/full-live.base"
livecheck() {
 local name=$1 rc=0
 shift
 local out="$tmpbase/receipts/$name"
 printf '%q ' "$@" >"$out.cmd"
 echo >>"$out.cmd"
 "$@" >"$out.log" 2>&1 || rc=$?
 echo "$rc" >"$out.rc"
 tail -5 "$out.log"
 return "$rc"
}
ulimit -v 1820000
livecheck full-live "$py" verify/verify_all.py --ler-base pin/main --circuit-base pin/main --jobs 1 --circuit-jobs 1
livecheck full-frontier "$py" verify/check_frontier.py --base pin/main --enforce 
