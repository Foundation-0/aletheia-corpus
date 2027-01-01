#!/bin/bash
set -euo pipefail
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r four inputs slabs *.cpp linear.hpp "$tmp"
cd "$tmp"
mkdir bin
case $1 in
slabs) bash "$root/slabs.sh"; g++ -O3 -march=native -std=c++20 exceptional.cpp -o bin/exceptional; bin/exceptional; diff -qr slabs "$root/slabs";;
pairs) cd four
g++ -O3 -std=c++20 -march=native solve.cpp -o solve
./solve >new; cmp new families.jsonl
sed 's/random(48947)/random(771992)/' ceiling.cpp >alternate.cpp
g++ -O3 -std=c++20 -march=native alternate.cpp -o alternate
./alternate independent >new; cmp new independent.jsonl;;
esac
echo PASS
