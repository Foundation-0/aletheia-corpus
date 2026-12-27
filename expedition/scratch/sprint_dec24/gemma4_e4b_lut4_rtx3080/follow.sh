set -eu
until test -e build-raw.mib; do sleep 2; done
test -e build-raw.json
./gpu.sh parity A
./gpu.sh parity B
./gpu.sh quality ih4 prefix
