set -euo pipefail
cd "$D"
for name in "$@"; do
  for mode in 0 1 2; do
   opt=()
   if [ $mode = 1 ]; then opt=(-O); fi
   if [ $mode = 2 ]; then opt=(-W error); fi
   (time python3 -I -B "${opt[@]}" src/oracle.py "$name" > "$W/work/$name.py$mode") 2> "$W/work/$name.err$mode" &
  done
  wait
done
