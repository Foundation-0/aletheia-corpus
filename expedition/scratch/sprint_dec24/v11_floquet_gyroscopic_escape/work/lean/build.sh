#!/bin/sh
# usage: build.sh P2 P3 ...
export LEAN_PATH=.
for f in "$@"; do echo "== $f"; lean -o $f.olean $f.lean || exit 1; done
