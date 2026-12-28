set -euo pipefail
while test -e /proc/1542738 && grep -q 'src/join.py' /proc/1542738/cmdline; do sleep 3; done
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
W=../work
function verify_search_log {
    cmp "$tmp/$1.txt" "results/$1.txt"
    echo "$1 reproduced"
}
"$W/coupled" 450000 > "$tmp/coupled.txt"
verify_search_log coupled
"$W/coupled" 55000 9 > "$tmp/wide.txt"
verify_search_log wide
"$W/coupled" 3500 8 > "$tmp/lengths.txt"
verify_search_log lengths
"$W/coupled" 8000000 7 zoom > "$tmp/zoom.txt"
verify_search_log zoom
python3 -I -B src/inputs.py deep | "$W/deep" 6 > "$tmp/deep.txt"
verify_search_log deep
"$W/groups" data/board.csv 300 721937 > "$tmp/groups.txt"
verify_search_log groups
