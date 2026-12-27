#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$1"
for tag in qwen4_hd_{370,371} llama_rope_{370,371} alibi_{370,371} no_csot_{370,371} no_delay_{370,371} {llama_rope,alibi}_370{b,c}; do
  script=evaluate.py
  name="$tag.eval"
  if [[ $tag == qwen4_hd_* ]]; then
    script=ptq128.py
    name="$tag.ptq128"
  fi
  if [[ -f $name.json ]]; then
    test -f "$name.post.json"
    continue
  fi
  date
  bash run.sh "$script" "$name" "$tag" "$work"
done
