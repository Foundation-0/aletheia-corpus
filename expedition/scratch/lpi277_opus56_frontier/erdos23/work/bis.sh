#!/bin/bash
# bis.sh K noC5 loInv hiInv lo hi mind : largest 1/f certified
K=$1;C=$2;a=$3;b=$4
for i in $(seq 1 ${8:-9}); do m=$(python3 -c "print(($a+$b)/2)"); f=$(python3 -c "print(1/$m)"); r=$(./flagsdp $K $C $f ${5:--1} ${6:--1} ${7:-0} 2>/dev/null | grep RESULT); if echo "$r" | grep -q CERT; then a=$m; else b=$m; fi; done
echo "K=$K noC5=$C dens[$5,$6] mind=$7 : certified 1/f=$a  fails $b"
