#!/bin/sh
# regenerates work/cert_k3_exact.txt (deterministic content, no timings)
set -e
cd "$(dirname "$0")"
g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread bfs_k3_exact.cpp -o bin/bfs_k3_exact
{ for n in 4 5 6 7 8 9 10; do bin/bfs_k3_exact graphs $n; done
  for n in 2 3 4 5 6 7 8 9 10; do bin/bfs_k3_exact limits $n; done
  echo "COMPLETE"; } > cert_tmp.txt
mv cert_tmp.txt cert_k3_exact.txt
