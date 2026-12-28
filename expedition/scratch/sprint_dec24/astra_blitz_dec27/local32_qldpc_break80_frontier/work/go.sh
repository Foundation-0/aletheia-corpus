set -eu
cd work
python3 pre.py
for code in "$@"; do
 time ./prove find < "$code.in" > "$code.sol" && cat "$code.sol"
done
python3 publish.py
