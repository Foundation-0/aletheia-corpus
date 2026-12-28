f="$1"; k="$2"; reps="$3"; steps="$4"; rng="$5"
read n d w m <<< "$(echo "${f#a}" | tr . ' ')"
mkdir -p fin/$f
if ! test -s fin/$f/current; then (for a in $f hunt/$f/current more/$f/current;do if test -e $a; then echo "$(grep -vc '^\$' $a) $a";fi;done)|sort -rn|head -1|while read m file;do grep -v '^\$' $file >fin/$f/current;done;fi
cd fin/$f
for ((i=1;i<=reps;i++));do
 m=$(wc -l <current)
 dest="a$n.$d.$w.${m}H"
 cp current "$dest"
 if ! test -s "$dest.alt" || test "$(cat k 2>/dev/null)" != "$k";then ../../trades $n $d $w $k out <"$dest" > "$dest.alt"; echo "$k">k;fi
 ../../quick "$dest" $steps $((rng+i)) || exit 1
 if test -s "$dest.win";then cp "$dest.win" current;fi
done
