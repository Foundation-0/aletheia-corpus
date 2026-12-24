#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++17 -march=native -O3 fast.cc -o fast
g++ -std=c++17 -march=native -O3 sat.cc -o sat
./sat <hi3.eight >step8
cmp step8 core.txt
for n in 8 9 10 11 12 13 14
do
    ./fast 91 6 450 <"step$n" >chosen
    ./sat 91 <chosen >"step$((n+1))"
done
python3 -I -B canonical.py step15 >sorted.txt
cmp sorted.txt ../teorth_c49a/automaton.txt
