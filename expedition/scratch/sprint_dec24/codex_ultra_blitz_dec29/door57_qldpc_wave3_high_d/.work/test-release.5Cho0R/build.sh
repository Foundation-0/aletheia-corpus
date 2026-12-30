#!/usr/bin/env bash
set -eu
source env.sh
mkdir -p .work
opts=(-std=c11 -Wall -Wextra -Wpedantic -O3 -march=native)
cc "${opts[@]}" exact_css_dist.c -o .work/exact
cc "${opts[@]}" search_2bga_qldpc.c -o .work/search
cc "${opts[@]}" layout.c -lm -o .work/layout
