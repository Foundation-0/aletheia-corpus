set -eu
cd deliverable
g++ -O3 -std=c++17 -mpopcnt -Wall -Wextra -Werror src/prove.cpp -o ../work/finalproof
for opt in "" "-O" "-W error"; do
 python3 -I -B $opt src/tamper.py ../work/finalproof >"../work/tamper$opt.csv"
 cmp "../work/tamper.csv" "../work/tamper$opt.csv"
done
cp ../work/tamper.csv results/negative.csv
python3 -I -B src/replay.py ../work/finalproof >results/cpp.csv
python3 -I -B src/replay.py ../work/finalproof find >results/discovery.csv
python3 -I -B -W error src/construct.py ../work/sources >results/construction.csv
python3 -I -B src/emit.py
