for f in refs/{sk-3_11,sk-4_26,ss-4_32,kk-4_22,ss-3_15,kg-4_36,kk-5_48,ss-5_59}.seed; do
 n=${f#refs/}
 ./structured "$1" "$2" struct/$n.$1 < $f 2> struct/$n.$1.log
 echo $n; tail -4 struct/$n.$1.log
done
