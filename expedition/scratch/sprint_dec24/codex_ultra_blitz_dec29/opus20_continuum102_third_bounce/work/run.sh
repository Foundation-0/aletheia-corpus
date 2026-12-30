#!/bin/sh
# case n
c=$1; n=$2
CK=work/ck_${c}_$n timeout 1500 work/k_d work/i_${c}_$n.txt $n .9 .001 .02 0 0 .9 > work/${c}_k_$n.txt 2>/dev/null
