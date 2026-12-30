#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
mkdir -p .tools .bin
fetch_proof_tool() {
  local name=$1 remote=$2 hash=$3
  git init -q ".tools/$name"
  git -C ".tools/$name" fetch -q --depth 1 "https://github.com/$remote.git" "$hash"
  git -C ".tools/$name" checkout -q --detach "$hash"
  git -C ".tools/$name" rev-parse HEAD
}
fetch_proof_tool kissat arminbiere/kissat 8af8e56f174b778aef3aa45af9f739b2a5f492c2
fetch_proof_tool drat-trim marijnheule/drat-trim 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
(cd .tools/kissat && ./configure && make -s -j2)
(cd .tools/drat-trim && gcc -D_DEFAULT_SOURCE drat-trim.c -std=c99 -O2 -o drat-trim)
install -m755 .tools/kissat/build/kissat .tools/drat-trim/drat-trim .bin/
sha256sum .bin/*
.bin/kissat --version
