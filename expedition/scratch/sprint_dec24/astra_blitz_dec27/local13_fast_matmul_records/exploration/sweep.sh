for f in refs/*.in; do
 n=${f#refs/}
 ./walk "$1" "$2" run/$n.$1 < $f 2> run/$n.$1.log
 echo $n; head -1 run/$n.$1.log; tail -1 run/$n.$1.log
done
