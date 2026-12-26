
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 512, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 12, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 2048, 'r0_': 106496}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 512
    r0_numel = 8
    R0_BLOCK: tl.constexpr = 8
    rnumel = r0_numel
    RBLOCK: tl.constexpr = R0_BLOCK
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:, None]
    xmask = xindex < xnumel
    r0_index = tl.arange(0, R0_BLOCK)[None, :]
    r0_offset = 0
    r0_mask = r0_index < r0_numel
    roffset = r0_offset
    rindex = r0_index
    x1 = ((xindex // 64) % 2)
    r0_7 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 128
    r0_8 = r0_index // 2
    r0_3 = (r0_index % 2)
    r0_4 = ((r0_index // 2) % 2)
    r0_5 = r0_index // 4
    x6 = xindex
    tmp78 = tl.load(in_ptr9 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp84 = tl.load(in_ptr10 + (x6), xmask, eviction_policy='evict_last')
    tmp94 = tl.load(in_ptr11 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp0 = (x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (r0_7 + 8*x0 + 1024*x2), r0_mask & tmp3 & xmask, eviction_policy='evict_last', other=0.0)
    tmp5 = tl.full([1, 1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1, 1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = tl.full([1, 1], 0, tl.int64)
    tmp10 = tmp1 == tmp9
    tmp11 = tmp8 & tmp10
    tmp12 = tl.full([1, 1], float("nan"), tl.float32)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp11, tmp12, tmp13)
    tmp15 = tl.where(tmp11, tmp14, tmp5)
    tmp16 = tmp6 + tmp15
    tmp17 = tmp3 & tmp10
    tmp18 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp19 = tl.full([1, 1], 0, tl.int64)
    tmp20 = tmp18 >= tmp19
    tmp21 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp22 = (tmp21).to(tl.int64)
    tmp23 = tl.full([1, 1], 2, tl.int64)
    tmp24 = tmp22 < tmp23
    tmp25 = tmp24 & tmp17
    tmp26 = tl.load(in_ptr1 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp25 & xmask, eviction_policy='evict_last', other=0.0)
    tmp27 = tl.load(in_ptr2 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp25 & xmask, eviction_policy='evict_last', other=0.0)
    tmp28 = tmp26 + tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp25, tmp28, tmp29)
    tmp31 = tmp18 >= tmp23
    tmp32 = tl.full([1, 1], 4, tl.int64)
    tmp33 = tmp18 < tmp32
    tmp34 = tmp31 & tmp17
    tmp35 = tl.load(in_ptr3 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp34 & xmask, eviction_policy='evict_last', other=0.0)
    tmp36 = tl.load(in_ptr4 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp34 & xmask, eviction_policy='evict_last', other=0.0)
    tmp37 = tmp35 + tmp36
    tmp38 = tl.full(tmp37.shape, 0.0, tmp37.dtype)
    tmp39 = tl.where(tmp34, tmp37, tmp38)
    tmp40 = tl.where(tmp24, tmp30, tmp39)
    tmp41 = tl.full(tmp40.shape, 0.0, tmp40.dtype)
    tmp42 = tl.where(tmp17, tmp40, tmp41)
    tmp43 = tl.where(tmp17, tmp42, tmp5)
    tmp44 = tmp16 + tmp43
    tmp45 = tmp1 >= tmp2
    tmp46 = ((((-1) + x1) % 2)).to(tl.int64)
    tmp47 = (tmp46).to(tl.int64)
    tmp48 = tmp47 == tmp9
    tmp49 = tmp45 & tmp48
    tmp50 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp51 = tl.full([1, 1], 0, tl.int64)
    tmp52 = tmp50 >= tmp51
    tmp53 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp54 = (tmp53).to(tl.int64)
    tmp55 = tl.full([1, 1], 2, tl.int64)
    tmp56 = tmp54 < tmp55
    tmp57 = tmp56 & tmp49
    tmp58 = tl.load(in_ptr5 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp57 & xmask, eviction_policy='evict_last', other=0.0)
    tmp59 = tl.load(in_ptr6 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp57 & xmask, eviction_policy='evict_last', other=0.0)
    tmp60 = tmp58 + tmp59
    tmp61 = tl.full(tmp60.shape, 0.0, tmp60.dtype)
    tmp62 = tl.where(tmp57, tmp60, tmp61)
    tmp63 = tmp50 >= tmp55
    tmp64 = tl.full([1, 1], 4, tl.int64)
    tmp65 = tmp50 < tmp64
    tmp66 = tmp63 & tmp49
    tmp67 = tl.load(in_ptr7 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp66 & xmask, eviction_policy='evict_last', other=0.0)
    tmp68 = tl.load(in_ptr8 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp66 & xmask, eviction_policy='evict_last', other=0.0)
    tmp69 = tmp67 + tmp68
    tmp70 = tl.full(tmp69.shape, 0.0, tmp69.dtype)
    tmp71 = tl.where(tmp66, tmp69, tmp70)
    tmp72 = tl.where(tmp56, tmp62, tmp71)
    tmp73 = tl.full(tmp72.shape, 0.0, tmp72.dtype)
    tmp74 = tl.where(tmp49, tmp72, tmp73)
    tmp75 = tl.where(tmp49, tmp74, tmp5)
    tmp76 = tmp44 + tmp75
    tmp77 = -tmp76
    tmp79 = tmp77 * tmp78
    tmp80 = tl.broadcast_to(tmp79, [XBLOCK, R0_BLOCK])
    tmp82 = tl.where(r0_mask & xmask, tmp80, 0)
    tmp83 = tl.sum(tmp82, 1)[:, None].to(tl.float32)
    tmp85 = tl.full([1, 1], 1e-38, tl.float32)
    tmp86 = tl.maximum(tmp84, tmp85, tl.PropagateNan.ALL)
    tmp87 = tl.sqrt_rn(tmp86)
    tmp88 = (tmp76 / tmp87)
    tmp89 = tmp84 > tmp85
    tmp90 = tl.full([1, 1], 2.0, tl.float32)
    tmp91 = tmp87 * tmp90
    tmp92 = (tmp83 / tmp91)
    tmp93 = tl.where(tmp89, tmp92, tmp5)
    tmp95 = tmp94 * tmp90
    tmp96 = tmp93 * tmp95
    tmp97 = tmp88 + tmp96
    tl.store(in_out_ptr0 + (r0_7 + 8*x6), tmp97, r0_mask & xmask)
