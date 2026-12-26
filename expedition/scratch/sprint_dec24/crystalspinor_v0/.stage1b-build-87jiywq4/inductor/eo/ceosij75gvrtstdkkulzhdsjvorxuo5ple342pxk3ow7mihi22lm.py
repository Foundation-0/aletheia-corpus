
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_30', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 8, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 917504}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_30(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 2)
    x7 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x5 = xindex // 1024
    x8 = (xindex % 512)
    x9 = xindex // 512
    tmp0 = (x4).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x4).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x7).to(tl.int32)
    tmp8 = tl.full([1], 0, tl.int64)
    tmp9 = tmp7 >= tmp8
    tmp10 = (x7).to(tl.int64)
    tmp11 = (tmp10).to(tl.int64)
    tmp12 = tl.full([1], 2, tl.int64)
    tmp13 = tmp11 < tmp12
    tmp14 = tmp13 & tmp6
    tmp15 = tl.load(in_ptr0 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp14, other=0.0)
    tmp16 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp14, other=0.0)
    tmp17 = tmp15 - tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp14, tmp17, tmp18)
    tmp20 = tmp7 >= tmp12
    tmp21 = tl.full([1], 4, tl.int64)
    tmp22 = tmp7 < tmp21
    tmp23 = tmp20 & tmp6
    tmp24 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp23, other=0.0)
    tmp25 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp23, other=0.0)
    tmp26 = tmp24 + tmp25
    tmp27 = tl.full(tmp26.shape, 0.0, tmp26.dtype)
    tmp28 = tl.where(tmp23, tmp26, tmp27)
    tmp29 = tl.where(tmp13, tmp19, tmp28)
    tmp30 = tl.full(tmp29.shape, 0.0, tmp29.dtype)
    tmp31 = tl.where(tmp6, tmp29, tmp30)
    tmp32 = tmp0 >= tmp5
    tmp33 = tl.full([1], 2, tl.int64)
    tmp34 = tmp0 < tmp33
    tmp35 = (x7).to(tl.int32)
    tmp36 = tl.full([1], 0, tl.int64)
    tmp37 = tmp35 >= tmp36
    tmp38 = (x7).to(tl.int64)
    tmp39 = (tmp38).to(tl.int64)
    tmp40 = tl.full([1], 2, tl.int64)
    tmp41 = tmp39 < tmp40
    tmp42 = tmp41 & tmp32
    tmp43 = tl.load(in_ptr4 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp42, eviction_policy='evict_last', other=0.0)
    tmp44 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp42, eviction_policy='evict_last', other=0.0)
    tmp45 = tmp43 - tmp44
    tmp46 = tl.full(tmp45.shape, 0.0, tmp45.dtype)
    tmp47 = tl.where(tmp42, tmp45, tmp46)
    tmp48 = tmp35 >= tmp40
    tmp49 = tl.full([1], 4, tl.int64)
    tmp50 = tmp35 < tmp49
    tmp51 = tmp48 & tmp32
    tmp52 = tl.load(in_ptr6 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp51, eviction_policy='evict_last', other=0.0)
    tmp53 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp51, eviction_policy='evict_last', other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tl.where(tmp41, tmp47, tmp56)
    tmp58 = tl.full(tmp57.shape, 0.0, tmp57.dtype)
    tmp59 = tl.where(tmp32, tmp57, tmp58)
    tmp60 = tl.where(tmp6, tmp31, tmp59)
    tl.store(out_ptr0 + (x8 + 1024*x9), tmp60, None)
