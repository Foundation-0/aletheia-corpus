n=$1;k=$2;reps=$3
f=$(echo a$n.8.7*H); mkdir -p roam/$f; cp fin/$f/current roam/$f/current
cd roam/$f
for ((i=1;i<=reps;i++));do
 m=$(wc -l <current); dest="a$n.8.7.${m}H"
 cp current "$dest"
 ../../trades $n 8 7 $k out <"$dest" > "$dest.alt"
 ../../roll "$dest" 3000 $((3000+i)) || exit 1
 cp "$dest.win" current || exit 1
done
