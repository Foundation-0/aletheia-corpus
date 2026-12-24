set -eu
ulimit -c 0
time g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic-errors -march=native -pthread kernel.cpp -o kernel
time ./kernel > out2
cmp out out2
time g++ -std=c++20 -O2 -march=native -pthread -fsanitize=undefined -fno-sanitize-recover=undefined kernel.cpp -o checked
time ./checked > out3
cmp out out3
