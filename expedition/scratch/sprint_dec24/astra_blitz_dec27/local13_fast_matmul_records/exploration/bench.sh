for f in refs/*.in; do
 n=${f#refs/}
 if ! grep -q '?' $f && test "$(sed -n 3p $f|wc -c)" -le 33 && ! [[ $n =~ 2x(4x(9|1.)|5x(7|8|9|10)|6x.) ]];then
 ./bench "$n" "$1" < $f > swaps/$n 
 fi
done
