n=$1
i=0
while read line;do 
 i=$((i+1)); echo "$line"|tr ' ' '\n' > mask$n
 python3 -I -B test8.py mask$n "$2" > tmp/new$n 
 echo -n "$i "; ./probe "$n" 8 "$3" <tmp/new$n
done <out$n.hits
