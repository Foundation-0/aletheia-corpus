set -euo pipefail
cd "$D"
python3 -I -B src/tamper.py ../work/prove >../work/neg0
python3 -I -O -B src/tamper.py ../work/prove >../work/neg1
python3 -I -B -W error src/tamper.py ../work/prove >../work/neg2
cmp ../work/neg0 ../work/neg1
cmp ../work/neg0 ../work/neg2
cp ../work/neg0 results/negative.csv
wc -l results/negative.csv
