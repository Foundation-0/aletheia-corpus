#!/bin/bash
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
find ../../.. -type f \( -iname '*.pt' -o -iname '*.pth' -o -iname '*.safetensors' -o -iname '*.bin' -o -iname '*.gguf' -o -iname '*.slq?' -o -iname '*.slhs' -o -iname '*.slgb' \) | sort > after.weights
comm -13 before.weights after.weights > added.weights
wc -l before.weights after.weights added.weights
test ! -s added.weights
test -z "$(find . -type f \( -iname '*.pt' -o -iname '*.pth' -o -iname '*.safetensors' -o -iname '*.bin' -o -iname '*.gguf' -o -iname '*.slq?' -o -iname '*.slhs' -o -iname '*.slgb' \) -print -quit)"
