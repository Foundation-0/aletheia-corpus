set -eu
export CUDA_VISIBLE_DEVICES=""
p=$HOME/.venvs/aletheia-gpu/bin/python3
for mode in A B C; do opts=(-I -B); case $mode in B) opts=(-I -O -B);; C) opts+=(-W error);; esac
"$p" "${opts[@]}" -m unittest discover -s tests -v > ../r4/$mode.log 2>&1
"$p" "${opts[@]}" ../r4/metrics.py > ../r4/$mode.json
done
sha256sum ../r4/?.json
