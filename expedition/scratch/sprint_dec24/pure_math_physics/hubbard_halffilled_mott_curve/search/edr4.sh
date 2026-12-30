cd "$(dirname "$0")/.."
while pgrep -f "final2.py solve s1224c" >/dev/null; do sleep 0.5; done
python3 -I -B ed_sanity.py > ed_run1.log 2>&1; echo "rc $?" > search/log/ed.rc
python3 -I -O -B ed_sanity.py > ed_run2.log 2>&1; echo "rc $?" >> search/log/ed.rc
python3 -I -B -W error ed_sanity.py > ed_run3.log 2>&1; echo "rc $?" >> search/log/ed.rc
