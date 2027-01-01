#!/bin/bash
set -eu
g++ -O3 -march=native -std=c++17 walk.cpp -o walk
mkdir -p logs hits
starts=(drop*.in short95.in 96.in)
(
for k in "${!starts[@]}"; do
  ./walk "${starts[k]}" $((489100+k)) 600000000 50 0 180 0 0 hits/a$k >logs/a$k.log
done
)&
(
for k in "${!starts[@]}"; do
  ./walk "${starts[k]}" $((489200+k)) 350000000 63 1 395 0 1 hits/b$k >logs/b$k.log
done
)&
(
for k in "${!starts[@]}"; do
  ./walk "${starts[k]}" $((489300+k)) 350000000 88 2 750 0 0 hits/c$k >logs/c$k.log
done
)&
wait
