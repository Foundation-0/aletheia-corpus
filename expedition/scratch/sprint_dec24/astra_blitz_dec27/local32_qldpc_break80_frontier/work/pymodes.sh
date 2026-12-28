set -eu
cd deliverable
batch=$1
shift
for opt in "" "-O" "-W error"; do
 f="../work/$batch$opt.csv"
 if [ -z "$opt" ] && [ -s "$f" ]; then
  test $(wc -l < "$f") -eq $(($# + 1))
 else
  time python3 -I -B $opt src/oracle.py "$@" >"$f"
 fi
 cmp "../work/$batch.csv" "$f"
 echo "$batch $opt verified"
done
