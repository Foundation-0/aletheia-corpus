#!/bin/sh
set -eu

export CUDA_VISIBLE_DEVICES=''
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM

gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -DE8_TEST_MAIN e8_gemv.c -o "$tmp/e8_native"
"$tmp/e8_native" > "$tmp/native.log"
grep -q '^e8 selftest: PASS' "$tmp/native.log"

gcc -std=c11 -O3 -mavx2 -mno-avx512f -Wall -Wextra -Werror -DE8_TEST_MAIN e8_gemv.c -o "$tmp/e8_avx2"
"$tmp/e8_avx2" > "$tmp/avx2.log"
grep -q '^e8 selftest: PASS' "$tmp/avx2.log"

gcc -std=c11 -O2 -DE8_SCALAR -Wall -Wextra -Werror -DE8_TEST_MAIN e8_gemv.c -o "$tmp/e8_scalar"
"$tmp/e8_scalar" > "$tmp/scalar.log"
grep -q '^e8 selftest: PASS' "$tmp/scalar.log"

gcc -std=c11 -O3 -mavx2 -mavxvnni -mno-avx512f -DE8_TEST_MAIN -Wall -Wextra -Werror -c e8_gemv.c -o "$tmp/avx_vnni.o"

gcc -std=c11 -O1 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie -Wall -Wextra -Werror -DE8_TEST_MAIN e8_gemv.c -o "$tmp/e8_sanitized"
"$tmp/e8_sanitized" > "$tmp/sanitized.log"
grep -q '^e8 selftest: PASS' "$tmp/sanitized.log"

gcc -std=c11 -O3 -march=native -shared -fPIC e8_gemv.c -o libe8.so

src_sha=$(sha256sum e8_gemv.c | awk '{print $1}')
native_line=$(cat "$tmp/native.log")
avx2_line=$(cat "$tmp/avx2.log")
scalar_line=$(cat "$tmp/scalar.log")
sanitized_line=$(cat "$tmp/sanitized.log")

cat > native_receipt.txt <<RECEIPT
e8 native kernel receipt
abi:
void e8_init(void);
void e8_decode(uint16_t code, int8_t *out);
int e8_gemv(const uint16_t *codes, const int8_t *x, const float *row_scale, float xscale, float *y, size_t rows, size_t cols);
source_sha256: $src_sha
shared_object: libe8.so
native_build: PASS ($native_line)
avx2_build: PASS ($avx2_line)
scalar_build: PASS ($scalar_line)
asan_ubsan_build: PASS ($sanitized_line)
validation: all codewords membership and decode vectors; exact scalar reference versus optimized short, tail, long, extreme-input, multi-row and multi-scale GEMV cases; invalid dimensions and overflow rejected
RECEIPT

cat native_receipt.txt
