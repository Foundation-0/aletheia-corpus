set -e
sweep() {
  echo "$1" "$2" "$3"
  ./lifts "$1.txt" "$2" "$3" "$4" 27849
}
for p in 10 9 8 7; do sweep 154-22-10-b $p 9 18000; done
for p in 13 12 11 10 9; do sweep 112-28-8 $p 8 70000; done
for t in 130-26-9 110-22-8 170-34-10; do
for p in 12 11 10 9; do sweep $t $p 9 20000; done
for p in 15 16 14 13; do sweep $t $p 10 19000; done
done
for p in 8 7 6; do sweep 144-18-9-b $p 9 23000; done
for p in 12 11 10 9; do sweep 84-14-8-b $p 9 12000; done
