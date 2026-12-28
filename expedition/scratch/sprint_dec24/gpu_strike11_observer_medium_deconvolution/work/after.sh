set -eu
cd "$(dirname "$0")"
until grep -q '^33 \(PASS\|FAIL\)' resume.txt; do
    if grep -qE 'ERROR\[|Traceback|rc=[1-9]' resume.txt; then exit 2; fi
    sleep 2
done
while [[ -e /tmp/g11_scratch ]] || pgrep -x "lake|leanchecker|lean" >/dev/null; do sleep 3; done
bash reference.sh --exclusive-slot > reference.txt 2>&1
bash build_summary.sh
