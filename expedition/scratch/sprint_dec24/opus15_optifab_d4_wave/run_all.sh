#!/bin/sh
# Regenerate every result.  JOBS parallel workers (default 6), about 1.5 GB each.
# Usage: PYTHON=python3 JOBS=6 sh run_all.sh
set -eu
cd "$(dirname "$0")"
PY="${PYTHON:-python3} -I -B"
J="${JOBS:-6}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p results
shard() {                                   # shard script command workers
    pids=""
    i=0
    while [ "$i" -lt "$3" ]; do
        $PY "benchmarks/$1" "$2" "$i" "$3" & pids="$pids $!"
        i=$((i + 1))
    done
    for p in $pids; do wait "$p"; done
}
shard bench2_photonics.py design "$J"
$PY benchmarks/bench2_photonics.py collect
shard bench2_photonics.py study "$J"
$PY benchmarks/bench2_photonics.py collect_study
pids=""
for e in smooth sharp; do for t in axial steered; do
    $PY benchmarks/bench3_ultrasound.py phases $e $t & pids="$pids $!"
done; done
for p in $pids; do wait "$p"; done
shard bench3_ultrasound.py judge "$J"
shard bench3_ultrasound.py predict "$J"
$PY benchmarks/bench3_ultrasound.py collect
# Timed runs, one at a time.
$PY benchmarks/bench1_dispersion.py table
$PY benchmarks/bench1_dispersion.py time
$PY benchmarks/bench1_dispersion.py freq
$PY benchmarks/bench2_photonics.py timing
$PY benchmarks/bench3_ultrasound.py envelope
rm -f results/_b2_*.npz results/_b2s_*.json results/_b3_*.json
$PY benchmarks/make_tables.py
