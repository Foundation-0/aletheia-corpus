#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES=""
kind=$1
shift
for slug in "$@"; do
  while ! test -s "receipts/$slug/local_commit.txt";do sleep 5;done
  bash checks.sh "$slug" "$kind"
done
