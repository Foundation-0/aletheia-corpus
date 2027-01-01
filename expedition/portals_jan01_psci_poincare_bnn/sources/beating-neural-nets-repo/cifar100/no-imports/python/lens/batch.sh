# Optional CPU launcher. The unmodified predictor in each fresh directory
# sees a contiguous, disjoint slice. Temporary slices remain in shards-*/.
set -eu
(( $#==1 && $1>0 )) || exit 2
bytes=$(wc -c <query.x)
(( bytes%3072 == 0 )) || exit 2
if ! (( bytes ));then : >pred;exit;fi
export LC_ALL=C
n=$((bytes/3072))
d=$(mktemp -d ./shards-XXXXXXXX)
split -b "$((3072*((n+$1-1)/$1)))" -a 4 query.x "$d/image-"
pids=()
for f in "$d"/image-*;do
    r="$f.run";mkdir "$r"
    mv "$f" "$r/query.x";ln -s "$(pwd)/model" "$(pwd)/predict.py" "$r/"
    ( cd "$r";python3 -I -S predict.py ) &
    pids+=("$!")
done
status=0
for p in "${pids[@]}";do wait "$p" || status=1;done
test "$status" = 0
cat "$d"/*.run/pred >"$d/pred"
test "$(wc -c <"$d/pred")" -eq "$n"
mv "$d/pred" pred
