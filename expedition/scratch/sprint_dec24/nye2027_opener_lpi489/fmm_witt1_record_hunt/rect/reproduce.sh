#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
python3 prepare.py
for x in lift sign component blocks class345; do
 g++ -std=c++17 -O3 -march=native -Wall -Wextra "$x.cpp" -o "$x"
done
./lift 445.in 455.in > seeds.log
./sign 345.in 355.in 455.in > sign.log
python3 prepare.py
./component 455.in 345.in 355.in > component.log
./blocks 1 355 455 > blocks.log
./class345 > class345.log
gzip -nf 345.class.jsonl
bash round1.sh
./lift runs/r1*.in > r1lift.log
bash round2.sh
bash trace.sh
bash probes.sh
bash zprobes.sh
bash extra.sh
bash check.sh
