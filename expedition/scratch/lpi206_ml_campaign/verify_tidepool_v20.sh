#!/usr/bin/env bash
set -euo pipefail
cd [REDACTED_SECRET:unix_home_path]/Projects/tidepool
root=[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice
stage=$root/stage3b_v20_pilot
export OMP_PLACES='{0},{1},{2},{3}' OMP_PROC_BIND=close OMP_NUM_THREADS=4 OMP_DYNAMIC=false TMPDIR="$stage"
guard=(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 600 --)
sha256sum -c "$stage/build.sha256"
for mode in simd-check scalar-check; do
  "${guard[@]}" ./tidepool --mode "$mode" --seed 23901 --threads 4 --arm all --out "$stage/$mode" --receipt "$stage/$mode.json" >"$stage/$mode.log" 2>&1
done
# Disable only the new certificate, using the same P4 weight bytes and inputs.
dest=$stage/P4_legacy_cert
point=23901/tidepool/wall/fp32
mkdir -p "$dest/$point"
cp "$stage/P4/$point/"{manifest.json,weights.f32} "$dest/$point/"
"${guard[@]}" ./tidepool --mode replay --checkpoint wall --precision fp32 --seed 23901 --threads 4 --arm tidepool \
  --data "$root/r3/MANIFEST.json" --out "$dest" --receipt "$dest.json" --v2-rank --v2-fast --v2-fwht-bent \
  --v2-sup-opt --v2-vis-anchor --ce-only >"$dest.log" 2>&1
# Compare the engineering path with the legacy receipt's exact update-2385 snapshot,
# and both shorter diagnostic endpoints, using the same numerical flags.
g++ -std=c++20 -O3 -march=native -mavx512f -pthread -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra \
  -Isrc -x c++ - -o "$stage/prefix_check" <<'CPP'
#include "experiment.hpp"
using namespace tp;
int main(int argc,char** argv){
  if(argc!=4)return 2;
  g_use_simd=variant.fast=true;
  omp_set_dynamic(0);
  Receipt r;auto data=audit(argv[1],r);
  TrainingStream stream(data,23901,false);
  Model<float> m(Arm::tidepool,23901);
  Optimizer opt(m);TrainingWorkspace ws;Abuf<float> grad(TRAINABLE_PARAMS);
  auto allocation=suffix_kkt_alloc();
  for(int i=1;i<=2385;++i){
    auto batch=stream.batch(allocation[(i-1)%256+1]);
    ws.gradient(m,batch,4,grad);opt.step(m,grad);
    if(i==2385||i==std::atoi(argv[2])||i==std::atoi(argv[3]))
      std::cout<<i<<" "<<hash_weights(m)<<" "<<stream.digest()<<"\n";
  }
}
CPP
steps(){ tail -1 "$stage/$1/updates.csv" | cut -d, -f1; }
"${guard[@]}" "$stage/prefix_check" "$root/r3/MANIFEST.json" "$(steps P0)" "$(steps Fast)" > "$stage/prefix.log" 2>&1
