#!/bin/sh
# Output ./run in the caller's directory.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
native=$src/../no-imports/native
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cat "$native/linux.c" "$src/infer.c" >"$temp/engine.c"
gcc -Os -march=sapphirerapids -mprefer-vector-width=512 -ffixed-zmm31 -nostdinc \
    -ffreestanding -fno-strict-aliasing -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables \
    -DWORKERS="${WORKERS:-27}" -c "$temp/engine.c" -o "$temp/engine.o"
as "$native/matrix.s" -o "$temp/matrix.o"
ld -T "$native/program.ld" "$temp/engine.o" "$temp/matrix.o" -o run
printf 'run\n' | python3 -I -S "$native/trim.py"
