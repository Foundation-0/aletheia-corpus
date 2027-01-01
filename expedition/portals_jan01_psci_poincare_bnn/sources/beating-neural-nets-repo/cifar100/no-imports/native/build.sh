#!/bin/sh
# Build in the caller's scratch directory using GCC and GNU binutils.
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
compile='-nostdinc -ffreestanding -fno-stack-protector -mprefer-vector-width=512 -minline-all-stringops -mstringop-strategy=rep_8byte'
amx='-march=sapphirerapids -ffixed-zmm31 -ffast-math -fno-pie'
small='-std=gnu11 -fno-strict-aliasing -Os -fno-asynchronous-unwind-tables'
vision='-DWORKERS=27 -DTRACE -DKEPT=224 -DLOCATE=24 -DTILTS=3 -DINKS=4 -DSIZES=32,46,64,90,126 -DSEPARATE -DWAVES'
link_static() {
    program=$1; shift
    ld -T "$src/program.ld" "$@" -o "$program"
    printf '%s\n' "$program" | python3 -I -S "$src/trim.py"
}

case $1 in
    short753|short1530)
        gcc $compile -Ofast -march=x86-64-v4 -mtune=sapphirerapids -static -nostdlib -no-pie \
            -Wl,-e,e -s -Wl,--build-id=none,-z,noseparate-code -mcmodel=medium "$src/$1.c" -o run
        ;;
    rules|photos)
        cat "$src/linux.c" "$src/vision.c" "$src/votes.c" "$src/$1.c" > classifier.c
        as "$src/matrix.s" -o matrix.o
        if [ "$1" = photos ]; then
            gcc $compile $amx $small $vision -DVISIT_IMAGES -DSITES=2048 -DROUNDS=10 \
                -DFINAL_REVIEW -c classifier.c -o c.o
            link_static blank c.o matrix.o
        else
            gcc $compile $amx $small $vision -ffunction-sections -fdata-sections \
                -DRECORD -c classifier.c -o c.o
            link_static run c.o matrix.o --gc-sections
            link_static learn c.o matrix.o --gc-sections --defsym train=write_book -u write_book
        fi
        ;;
    pairs256|pairs1024|columns256|columns1024)
        case $1 in *1024) h=256 ;; *) h=128 ;; esac
        case $1 in pairs*) spread=1 ;; *) spread=0 ;; esac
        as --defsym SPREAD=$spread --defsym H=$h --defsym EXPAND=$((h/128-1)) \
            --defsym FLIPS=2 "$src/pairs.s" -o pairs.o
        gcc $compile $amx -DH=$h -O2 -c "$src/pairs.c" -o fit.o
        link_static run pairs.o fit.o
        ;;
    prefix1704)
        for record in 0 1; do
            as --defsym RECORD=$record "$src/prefix.s" -o header.o
            objcopy -O binary -j .text header.o "header$record"
        done
        mv header0 prefix
        cat "$src/linux.c" "$src/reorder.c" > trainer.c
        gcc $compile $amx $small -DWORKERS=1 -DLENGTH="$(wc -c < prefix)" -O3 -c trainer.c -o c.o
        as "$src/matrix.s" -o matrix.o
        link_static reorder c.o matrix.o
        ;;
    *) echo "Unknown native version: $1" >&2; exit 64 ;;
esac
