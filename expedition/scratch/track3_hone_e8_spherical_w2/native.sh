#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec >native.log 2>&1
set -x

gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -shared -fPIC e8p.c -o libe8p.so

gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -DE8P_TEST_MAIN e8p.c -o e8p_test_native
./e8p_test_native

gcc -std=c11 -O3 -mavx2 -mno-avx512f -Wall -Wextra -Werror -DE8P_TEST_MAIN e8p.c -o e8p_test_avx2
./e8p_test_avx2

gcc -std=c11 -O1 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie -Wall -Wextra -Werror -DE8P_TEST_MAIN e8p.c -o e8p_test_san
./e8p_test_san

gcc -std=c11 -O3 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -shared -fPIC e8p.c -o libe8p_san.so
