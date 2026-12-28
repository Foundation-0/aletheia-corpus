n=$1
i=0
while read line;do 
 i=$((i+1)); echo "$line"|tr ' ' '\n' > try$n
 python3 -I -B test8.py try$n "$2" > tmp/se$n
 echo "$i"
 ./polish "$n" 8 "$3" 170 "$4" "tmp/o$n-$i" <tmp/se$n
done <out$n.hits
