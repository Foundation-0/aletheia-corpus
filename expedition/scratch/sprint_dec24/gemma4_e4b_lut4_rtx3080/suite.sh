set -eu
until test -f quality-ih4.mib; do sleep 2; done
test -f quality-ih4.json
./gpu.sh assignments A
./gpu.sh assignments raw
./gpu.sh quality raw
./gpu.sh quality A
./gpu.sh quality B
./gpu.sh bench all
for arm in ih4 A B bf16; do ./gpu.sh chat "$arm"; done
