// Compile-only check: the synthesizer drives the measured Warp primitive of step0b_static_cp_async.
#include "warp.cuh"
#include "branchless_ptx_synth.hpp"
template <class S> __device__ __forceinline__ void body(const uint4* src, Result* out, uint4* ring) {
    Warp<4, 4> tile(src, ring);
    Tick t = tile.start();
    bronze::emit<S>(tile);
    tile.finish(out, t);
}
using S8 = bronze::Lag<64, 8, 2048, 8>;
using S6 = bronze::Lag<64, 8>;
extern "C" __global__ void synth_lag8(const uint4* src, Result* out) { __shared__ uint4 ring[S8::smem_bytes / 16]; body<S8>(src, out, ring); }
extern "C" __global__ void synth_lag6(const uint4* src, Result* out) { __shared__ uint4 ring[S6::smem_bytes / 16]; body<S6>(src, out, ring); }
