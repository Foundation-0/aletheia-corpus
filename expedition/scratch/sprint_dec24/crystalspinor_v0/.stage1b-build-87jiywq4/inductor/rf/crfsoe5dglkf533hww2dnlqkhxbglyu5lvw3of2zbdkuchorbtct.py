
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 262144}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 16, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2244608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, xnumel, XBLOCK : tl.constexpr):
    xnumel = 262144
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 4)
    x9 = ((xindex // 512) % 128)
    x2 = ((xindex // 8) % 64)
    x5 = xindex // 65536
    x10 = xindex // 8
    x0 = (xindex % 2)
    x7 = xindex // 8192
    x11 = xindex
    x3 = ((xindex // 512) % 16)
    x8 = (xindex % 512)
    tmp53 = tl.load(in_ptr4 + (x8 + 512*x7), None, eviction_policy='evict_last')
    tmp54 = tl.load(in_ptr5 + (x2 + 64*x7), None, eviction_policy='evict_last')
    tmp60 = tl.load(in_ptr6 + (x2 + 64*x7), None, eviction_policy='evict_last')
    tmp66 = tl.load(in_ptr7 + (x8 + 8192*x7), None, eviction_policy='evict_last')
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x9).to(tl.int32)
    tmp8 = tl.full([1], 127, tl.int32)
    tmp9 = tmp7 == tmp8
    tmp10 = tl.load(in_ptr0 + (1 + 2*(x1) + 4*x2 + 256*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.full([1], 0.0, tl.float32)
    tmp12 = tl.where(tmp9, tmp10, tmp11)
    tmp13 = tl.load(in_ptr1 + (1 + 2*(x1) + 4*x10), tmp6, eviction_policy='evict_last', other=0.0)
    tmp14 = tmp12 + tmp13
    tmp15 = tl.load(in_ptr2 + (2*x0 + 4*x2 + 256*x7), tmp6, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tl.load(in_ptr0 + (2*(x1) + 4*x2 + 256*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.where(tmp9, tmp17, tmp11)
    tmp19 = tl.load(in_ptr1 + (2*(x1) + 4*x10), tmp6, eviction_policy='evict_last', other=0.0)
    tmp20 = tmp18 + tmp19
    tmp21 = tl.load(in_ptr3 + (2*x0 + 4*x2 + 256*x7), tmp6, eviction_policy='evict_last', other=0.0)
    tmp22 = tmp20 * tmp21
    tmp23 = tmp16 + tmp22
    tmp24 = tl.full(tmp23.shape, 0.0, tmp23.dtype)
    tmp25 = tl.where(tmp6, tmp23, tmp24)
    tmp26 = tmp0 >= tmp5
    tmp27 = tl.full([1], 4, tl.int64)
    tmp28 = tmp0 < tmp27
    tmp29 = (x9).to(tl.int32)
    tmp30 = tl.full([1], 127, tl.int32)
    tmp31 = tmp29 == tmp30
    tmp32 = tl.load(in_ptr0 + (1 + 2*((-2) + x1) + 4*x2 + 256*x5), tmp26, eviction_policy='evict_last', other=0.0)
    tmp33 = tl.full([1], 0.0, tl.float32)
    tmp34 = tl.where(tmp31, tmp32, tmp33)
    tmp35 = tl.load(in_ptr1 + (1 + 2*((-2) + x1) + 4*x10), tmp26, eviction_policy='evict_last', other=0.0)
    tmp36 = tmp34 + tmp35
    tmp37 = tl.load(in_ptr3 + (2*x0 + 4*x2 + 256*x7), tmp26, eviction_policy='evict_last', other=0.0)
    tmp38 = tmp36 * tmp37
    tmp39 = tl.load(in_ptr0 + (2*((-2) + x1) + 4*x2 + 256*x5), tmp26, eviction_policy='evict_last', other=0.0)
    tmp40 = tl.where(tmp31, tmp39, tmp33)
    tmp41 = tl.load(in_ptr1 + (2*((-2) + x1) + 4*x10), tmp26, eviction_policy='evict_last', other=0.0)
    tmp42 = tmp40 + tmp41
    tmp43 = -tmp42
    tmp44 = tl.load(in_ptr2 + (2*x0 + 4*x2 + 256*x7), tmp26, eviction_policy='evict_last', other=0.0)
    tmp45 = tmp43 * tmp44
    tmp46 = tmp38 + tmp45
    tmp47 = tl.full(tmp46.shape, 0.0, tmp46.dtype)
    tmp48 = tl.where(tmp26, tmp46, tmp47)
    tmp49 = tl.where(tmp6, tmp25, tmp48)
    tmp50 = (x3).to(tl.int32)
    tmp51 = tl.full([1], 15, tl.int32)
    tmp52 = tmp50 == tmp51
    tmp55 = tl.full([1], 1e-38, tl.float32)
    tmp56 = tl.maximum(tmp54, tmp55, tl.PropagateNan.ALL)
    tmp57 = tl.sqrt_rn(tmp56)
    tmp58 = (tmp53 / tmp57)
    tmp59 = tmp54 > tmp55
    tmp61 = tl.full([1], 2.0, tl.float32)
    tmp62 = tmp57 * tmp61
    tmp63 = (tmp60 / tmp62)
    tmp64 = tl.full([1], 0.0, tl.float32)
    tmp65 = tl.where(tmp59, tmp63, tmp64)
    tmp67 = tmp66 * tmp61
    tmp68 = tmp65 * tmp67
    tmp69 = tmp58 + tmp68
    tmp70 = tl.where(tmp52, tmp69, tmp64)
    tmp71 = tmp49 + tmp70
    tl.store(in_out_ptr0 + (x11), tmp71, None)
