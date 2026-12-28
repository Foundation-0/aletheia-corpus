for y in '33 4 4' '38 3 6' '42 3 7' '42 4 5' '54 3 9' '54 5 5'; do
 set -- $y
 for n in $(seq $1 $(($1+6))); do
 for b in $n 2 3 4 5 6 7 8; do
 if ((b==n || n%(b*b)==0));then timeout 12 ./more $n $b $2 $3;fi
 done; done
done
