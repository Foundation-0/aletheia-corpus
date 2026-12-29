#!/usr/bin/env bash
cd "$(dirname "$0")/../deliverable"
python3 -I ../work/mono.py gen
../work/pool.sh 'python3 -I ../work/mono.py gen; SECONDS=0; lean -DautoImplicit=false ../work/Mono.lean 2>&1 | tee ../work/mono.raw | python3 -I ../work/mono.py map > ../work/mono.new; echo "MONO $SECONDS s" >> ../work/mono.new; mv ../work/mono.new ../work/mono.out'
