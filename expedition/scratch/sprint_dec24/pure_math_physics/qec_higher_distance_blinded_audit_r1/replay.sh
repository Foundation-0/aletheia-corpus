#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
dst=$PWD/${2:-replay}
mkdir -p "$dst"
cd "${1:-$HOME/.cache/aletheia-snaps/qec_higher_distance_blinded_r1}"
python3 -I -B --version
sha256sum SHA256SUMS
sha256sum -c SHA256SUMS > "$dst/integrity.log"
for script in verify mutate; do
  for mode in normal optimize warnings; do
    case $mode in
      normal) options=(-I -B);;
      optimize) options=(-I -O -B);;
      warnings) options=(-I -B -W error);;
    esac
    base=$dst/$script-$mode
    python3 "${options[@]}" "${script}_qec_higher_distance.py" > "$base.out" 2> "$base.err"
    test ! -s "$base.err"
    cmp "$dst/$script-normal.out" "$base.out"
    printf '%s %s exit=0 stderr=0 ' "$script" "${options[*]}"
    sha256sum < "$base.out"
  done
done
cat "$dst/mutate-normal.out"
