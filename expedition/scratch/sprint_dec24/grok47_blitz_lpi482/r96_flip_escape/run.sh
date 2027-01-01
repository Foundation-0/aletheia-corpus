set -eu
gcc -O3 -march=native walk.c -o walk
./walk <63.in > control.log
for i in 0 1 2 3 4 5 6 7 8 9; do
 ./walk $((2027+i)) $i 300000 240 main$i.bin main$i.delta <96.in >main$i.log &
done
wait
cat main*.log
