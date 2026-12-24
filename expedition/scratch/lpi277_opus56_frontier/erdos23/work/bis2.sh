#!/bin/bash
# bis2.sh K noC5 loInv hiInv lo hi iters half
a=$3;b=$4
for i in $(seq 1 ${7:-8}); do m=$(python3 -c "print(($a+$b)/2)"); f=$(python3 -c "print(1/$m)"); r=$(timeout 50 ./flagsdp2 $1 $2 $f ${5:--1} ${6:--1} 0 14 ${8:-1} 2>/dev/null | grep RESULT); if echo "$r" | grep -q CERT; then a=$m; else b=$m; fi; done
echo "K=$1 noC5=$2 dens[$5,$6] half=$8: certified 1/f=$a  fails $b"
