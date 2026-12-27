set -eu
until test -f teacher-full.mib; do sleep 1; done
grep -q '^post_cleanup_allocated_bytes 0$' teacher-full.log
grep -q '292282, .nll_sum' teacher-full.log
./gpu.sh build A
./gpu.sh sensitivity validation
./gpu.sh build B
./gpu.sh build raw
