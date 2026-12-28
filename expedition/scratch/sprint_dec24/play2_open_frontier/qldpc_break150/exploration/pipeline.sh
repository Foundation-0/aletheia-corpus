set -eu
while pgrep -x layers >/dev/null; do sleep 2; done
cd deliverable
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror src/gaps.cpp -o ../gaps
for w in 6 8; do
 cp ../w${w}g13 codes/w$w.search
 time python3 -I -B -W error src/product.py codes/w$w.search codes/w$w.json
 time python3 -I -B -W error src/verify.py codes/w$w.json ../gaps > codes/w$w.replay
 cat codes/w$w.replay
done
