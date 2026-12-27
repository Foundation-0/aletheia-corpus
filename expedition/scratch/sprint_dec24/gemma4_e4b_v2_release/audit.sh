#!/bin/bash
set -eu
find ../../.. -type f \( -name '*.safetensors' -o -name '*.bin' -o -name '*.pt' \) | LC_ALL=C sort > after.weights
LC_ALL=C sort before.weights > before.sorted
LC_ALL=C comm -13 before.sorted after.weights > added.weights
wc -l before.weights after.weights added.weights
test -z "$(find . -type f \( -name '*.safetensors' -o -name '*.bin' -o -name '*.pt' \) -print -quit)"
head -15 added.weights
