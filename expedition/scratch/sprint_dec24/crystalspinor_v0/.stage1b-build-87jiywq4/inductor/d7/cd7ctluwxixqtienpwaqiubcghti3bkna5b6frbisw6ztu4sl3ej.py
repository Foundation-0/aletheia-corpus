
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_38', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2031616}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_38(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 8)
    x5 = xindex // 4096
    x6 = (xindex % 512)
    x8 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x9 = xindex // 512
    tmp0 = (x4).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x4).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x6 + 8192*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tmp0 >= tmp5
    tmp9 = tl.full([1], 8, tl.int64)
    tmp10 = tmp0 < tmp9
    tmp11 = (x8).to(tl.int32)
    tmp12 = tl.full([1], 0, tl.int64)
    tmp13 = tmp11 >= tmp12
    tmp14 = (x8).to(tl.int64)
    tmp15 = (tmp14).to(tl.int64)
    tmp16 = tl.full([1], 2, tl.int64)
    tmp17 = tmp15 < tmp16
    tmp18 = tmp17 & tmp8
    tmp19 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp18, other=0.0)
    tmp20 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp18, other=0.0)
    tmp21 = tmp19 - tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp18, tmp21, tmp22)
    tmp24 = tmp11 >= tmp16
    tmp25 = tl.full([1], 4, tl.int64)
    tmp26 = tmp11 < tmp25
    tmp27 = tmp24 & tmp8
    tmp28 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp27, other=0.0)
    tmp29 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp27, other=0.0)
    tmp30 = tmp28 + tmp29
    tmp31 = tl.full(tmp30.shape, 0.0, tmp30.dtype)
    tmp32 = tl.where(tmp27, tmp30, tmp31)
    tmp33 = tl.where(tmp17, tmp23, tmp32)
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp8, tmp33, tmp34)
    tmp36 = tl.where(tmp6, tmp7, tmp35)
    tl.store(out_ptr0 + (x6 + 1024*x9), tmp36, None)
