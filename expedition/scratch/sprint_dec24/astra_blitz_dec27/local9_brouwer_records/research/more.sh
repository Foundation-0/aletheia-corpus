file=$1
count=$2
loops=$3
k=$4
read n d w mm <<< "$(echo "${file#a}" | tr . ' ')"
mkdir -p more/$file
cp $file more/$file/orig
if test -s "$file.win";then cp "$file.win" more/$file/start;else grep -v '^\$' $file >more/$file/start;fi
cd more/$file
cp start current
for ((i=1;i<=loops;i++)); do
 m=$(wc -l <current)
 dest="a$n.$d.$w.${m}H"
 cp current "$dest"
 if ! test -f "$dest.alt"; then ../../trades $n $d $w $k out <"$dest" > "$dest.alt";fi
 ../../quick "$dest" $count $((1000+i)) || exit 1
 if test -s "$dest.win";then cp "$dest.win" current;fi
done
