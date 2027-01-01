#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798585963 FORCE_SOURCE_DATE=1
export TZ=UTC
mkdir -p build
export TMPDIR="$PWD/build"
for pass in 1 2 3 4; do
    pdflatex -no-shell-escape -file-line-error -interaction=nonstopmode -halt-on-error \
        -output-directory=build main.tex >"build/pass-$pass.txt" || {
        tail -40 "build/pass-$pass.txt"
        exit 1
    }
done
if grep -E 'undefined references|undefined citations|Rerun to get|Overfull|Missing character|multiply defined|LaTeX Warning|Package .* Warning|pdfTeX warning' build/main.log; then
    exit 1
fi
cp build/main.pdf determinacy.pdf
printf '%s\n' "Built determinacy.pdf"
