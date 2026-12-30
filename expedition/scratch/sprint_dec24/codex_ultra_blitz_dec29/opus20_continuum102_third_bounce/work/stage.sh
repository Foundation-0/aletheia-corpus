# case n from : double to the checkpoint, then 80-bit from there to 2.9
c=$1; n=$2; k=$3; b=${4:-f_l}
[ -s work/st_${c}_${n}_$k ] || CK=work/st_${c}_${n} timeout 600 work/f_d work/i_${c}_$n.txt $n .9 .001 .02 0 0 $k > work/${c}_s_$n.txt
RSD=$k RS=work/st_${c}_${n}_$k CK=work/sl_${c}_${n} timeout 1500 work/$b work/i_${c}_$n.txt $n .9 .001 .02 0 0 .9 > work/${c}_s${b}_$n.txt
