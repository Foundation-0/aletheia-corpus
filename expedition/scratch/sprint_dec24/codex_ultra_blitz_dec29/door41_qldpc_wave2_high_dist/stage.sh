#!/bin/bash
set -euo pipefail
source env.sh
for s in "$@"; do
 r=$PWD/receipts/$s
 d=$PWD/.runs/$s
 patch=$PWD/patches/$s.patch
 (
 cd "$d"
 git add "codes/$s.json" "certs/$s.json" "circuits/$s/memory_x.stim" "circuits/$s/memory_z.stim" "notes/$s.md"
 if ! git diff --cached --quiet;then
 git -c user.name='Local verification' -c user.email='review@invalid.example' -c commit.gpgsign=false commit -qm "$(cat "$tmpbase/drafts/$s.title.txt")"
 fi
 git diff --check pin/main HEAD
 git rev-parse HEAD > "$r/commit"
 git diff --name-only pin/main HEAD >"$r/paths.txt"
 test "$(wc -l < "$r/paths.txt")" = 5
 git diff --full-index --binary pin/main HEAD > "$patch"
 )
 git -C official apply --check "$patch"
 if grep -nEi '—|/home/|door[0-9]|/tmp/|wave [12]|sprint_dec' "$patch" drafts/"$s".*;then exit 1;fi
 echo "$s clean"
done
