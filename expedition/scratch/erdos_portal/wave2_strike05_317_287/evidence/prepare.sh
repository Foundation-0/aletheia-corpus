set -eu
while true; do
    if grep -q FAIL middle ahead; then echo missing; break; fi
    python3 -IB assemble.py "$1" > summary.txt
    if test -s "$1"; then
        cat summary.txt
        break
    fi
    sleep 4
done
