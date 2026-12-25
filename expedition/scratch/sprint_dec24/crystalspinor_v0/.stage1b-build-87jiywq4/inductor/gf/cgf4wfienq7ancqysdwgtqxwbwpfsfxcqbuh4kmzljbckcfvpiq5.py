
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 9, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 589824}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 2)
    x5 = xindex // 1024
    x6 = (xindex % 512)
    x8 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x9 = xindex
    tmp0 = (x4).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (x6 + 1024*x5), tmp3, eviction_policy='evict_last', other=0.0)
    tmp5 = tl.full([1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = tl.full([1], 0, tl.int64)
    tmp10 = tmp1 == tmp9
    tmp11 = tmp8 & tmp10
    tmp12 = tl.full([1], float("nan"), tl.float32)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp11, tmp12, tmp13)
    tmp15 = tl.where(tmp11, tmp14, tmp5)
    tmp16 = tmp6 + tmp15
    tmp17 = tmp3 & tmp10
    tmp18 = (x8).to(tl.int32)
    tmp19 = tl.full([1], 0, tl.int64)
    tmp20 = tmp18 >= tmp19
    tmp21 = (x8).to(tl.int64)
    tmp22 = (tmp21).to(tl.int64)
    tmp23 = tl.full([1], 2, tl.int64)
    tmp24 = tmp22 < tmp23
    tmp25 = tmp24 & tmp17
    tmp26 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp25, eviction_policy='evict_last', other=0.0)
    tmp27 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp25, eviction_policy='evict_last', other=0.0)
    tmp28 = tmp26 + tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp25, tmp28, tmp29)
    tmp31 = tmp18 >= tmp23
    tmp32 = tl.full([1], 4, tl.int64)
    tmp33 = tmp18 < tmp32
    tmp34 = tmp31 & tmp17
    tmp35 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp34, eviction_policy='evict_last', other=0.0)
    tmp36 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp34, eviction_policy='evict_last', other=0.0)
    tmp37 = tmp35 + tmp36
    tmp38 = tl.full(tmp37.shape, 0.0, tmp37.dtype)
    tmp39 = tl.where(tmp34, tmp37, tmp38)
    tmp40 = tl.where(tmp24, tmp30, tmp39)
    tmp41 = tl.full(tmp40.shape, 0.0, tmp40.dtype)
    tmp42 = tl.where(tmp17, tmp40, tmp41)
    tmp43 = tl.where(tmp17, tmp42, tmp5)
    tmp44 = tmp16 + tmp43
    tmp45 = tmp1 >= tmp2
    tmp46 = ((((-1) + x4) % 2)).to(tl.int64)
    tmp47 = (tmp46).to(tl.int64)
    tmp48 = tmp47 == tmp9
    tmp49 = tmp45 & tmp48
    tmp50 = (x8).to(tl.int32)
    tmp51 = tl.full([1], 0, tl.int64)
    tmp52 = tmp50 >= tmp51
    tmp53 = (x8).to(tl.int64)
    tmp54 = (tmp53).to(tl.int64)
    tmp55 = tl.full([1], 2, tl.int64)
    tmp56 = tmp54 < tmp55
    tmp57 = tmp56 & tmp49
    tmp58 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp57, eviction_policy='evict_last', other=0.0)
    tmp59 = tl.load(in_ptr6 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp57, eviction_policy='evict_last', other=0.0)
    tmp60 = tmp58 + tmp59
    tmp61 = tl.full(tmp60.shape, 0.0, tmp60.dtype)
    tmp62 = tl.where(tmp57, tmp60, tmp61)
    tmp63 = tmp50 >= tmp55
    tmp64 = tl.full([1], 4, tl.int64)
    tmp65 = tmp50 < tmp64
    tmp66 = tmp63 & tmp49
    tmp67 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp66, eviction_policy='evict_last', other=0.0)
    tmp68 = tl.load(in_ptr8 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp66, eviction_policy='evict_last', other=0.0)
    tmp69 = tmp67 + tmp68
    tmp70 = tl.full(tmp69.shape, 0.0, tmp69.dtype)
    tmp71 = tl.where(tmp66, tmp69, tmp70)
    tmp72 = tl.where(tmp56, tmp62, tmp71)
    tmp73 = tl.full(tmp72.shape, 0.0, tmp72.dtype)
    tmp74 = tl.where(tmp49, tmp72, tmp73)
    tmp75 = tl.where(tmp49, tmp74, tmp5)
    tmp76 = tmp44 + tmp75
    tl.store(in_out_ptr0 + (x9), tmp76, None)
