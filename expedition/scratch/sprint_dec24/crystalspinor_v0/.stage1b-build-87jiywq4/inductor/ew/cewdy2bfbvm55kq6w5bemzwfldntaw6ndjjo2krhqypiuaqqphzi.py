
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 1024, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'in_ptr13': '*fp32', 'in_ptr14': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]], (15,): [['tt.divisibility', 16]], (16,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 15, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 4096, 'r0_': 212992}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, in_ptr13, in_ptr14, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 1024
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
    x1 = ((xindex // 64) % 4)
    r0_7 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 256
    x6 = xindex
    r0_8 = r0_index // 2
    r0_3 = (r0_index % 2)
    r0_4 = ((r0_index // 2) % 2)
    r0_5 = r0_index // 4
    tmp104 = tl.load(in_ptr13 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp105 = tl.load(in_ptr14 + (x6), xmask, eviction_policy='evict_last')
    tmp0 = (x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (r0_7 + 8*x0 + 1024*x1 + 2048*x2), r0_mask & tmp3 & xmask, eviction_policy='evict_first', other=0.0)
    tmp5 = tl.full([1, 1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1, 1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = (((x6 // 64) % 2)).to(tl.int64)
    tmp10 = (tmp9).to(tl.int64)
    tmp11 = tl.full([1, 1], 0, tl.int64)
    tmp12 = tmp10 == tmp11
    tmp13 = tmp8 & tmp12
    tmp14 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp15 = tl.full([1, 1], 0, tl.int64)
    tmp16 = tmp14 >= tmp15
    tmp17 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp18 = (tmp17).to(tl.int64)
    tmp19 = tl.full([1, 1], 2, tl.int64)
    tmp20 = tmp18 < tmp19
    tmp21 = tmp20 & tmp13
    tmp22 = tl.load(in_ptr1 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp21 & xmask, eviction_policy='evict_last', other=0.0)
    tmp23 = tl.load(in_ptr2 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp21 & xmask, eviction_policy='evict_last', other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tmp14 >= tmp19
    tmp28 = tl.full([1, 1], 4, tl.int64)
    tmp29 = tmp14 < tmp28
    tmp30 = tmp27 & tmp13
    tmp31 = tl.load(in_ptr3 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_last', other=0.0)
    tmp32 = tl.load(in_ptr4 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_last', other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tl.where(tmp20, tmp26, tmp35)
    tmp37 = tl.full(tmp36.shape, 0.0, tmp36.dtype)
    tmp38 = tl.where(tmp13, tmp36, tmp37)
    tmp39 = tl.where(tmp13, tmp38, tmp5)
    tmp40 = tmp6 + tmp39
    tmp41 = tl.full([1, 1], 3, tl.int64)
    tmp42 = tmp1 < tmp41
    tmp43 = tmp42 & tmp12
    tmp44 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp45 = tl.full([1, 1], 0, tl.int64)
    tmp46 = tmp44 >= tmp45
    tmp47 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp48 = (tmp47).to(tl.int64)
    tmp49 = tl.full([1, 1], 2, tl.int64)
    tmp50 = tmp48 < tmp49
    tmp51 = tmp50 & tmp43
    tmp52 = tl.load(in_ptr5 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp51 & xmask, eviction_policy='evict_first', other=0.0)
    tmp53 = tl.load(in_ptr6 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp51 & xmask, eviction_policy='evict_first', other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tmp44 >= tmp49
    tmp58 = tl.full([1, 1], 4, tl.int64)
    tmp59 = tmp44 < tmp58
    tmp60 = tmp57 & tmp43
    tmp61 = tl.load(in_ptr7 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp62 = tl.load(in_ptr8 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp63 = tmp61 + tmp62
    tmp64 = tl.full(tmp63.shape, 0.0, tmp63.dtype)
    tmp65 = tl.where(tmp60, tmp63, tmp64)
    tmp66 = tl.where(tmp50, tmp56, tmp65)
    tmp67 = tl.full(tmp66.shape, 0.0, tmp66.dtype)
    tmp68 = tl.where(tmp43, tmp66, tmp67)
    tmp69 = tl.where(tmp43, tmp68, tmp5)
    tmp70 = tmp40 + tmp69
    tmp71 = tmp1 >= tmp2
    tmp72 = ((((-1) + x1) % 2)).to(tl.int64)
    tmp73 = (tmp72).to(tl.int64)
    tmp74 = tmp73 == tmp11
    tmp75 = tmp71 & tmp74
    tmp76 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp77 = tl.full([1, 1], 0, tl.int64)
    tmp78 = tmp76 >= tmp77
    tmp79 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp80 = (tmp79).to(tl.int64)
    tmp81 = tl.full([1, 1], 2, tl.int64)
    tmp82 = tmp80 < tmp81
    tmp83 = tmp82 & tmp75
    tmp84 = tl.load(in_ptr9 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp83 & xmask, eviction_policy='evict_first', other=0.0)
    tmp85 = tl.load(in_ptr10 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp83 & xmask, eviction_policy='evict_first', other=0.0)
    tmp86 = tmp84 + tmp85
    tmp87 = tl.full(tmp86.shape, 0.0, tmp86.dtype)
    tmp88 = tl.where(tmp83, tmp86, tmp87)
    tmp89 = tmp76 >= tmp81
    tmp90 = tl.full([1, 1], 4, tl.int64)
    tmp91 = tmp76 < tmp90
    tmp92 = tmp89 & tmp75
    tmp93 = tl.load(in_ptr11 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp94 = tl.load(in_ptr12 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tl.where(tmp82, tmp88, tmp97)
    tmp99 = tl.full(tmp98.shape, 0.0, tmp98.dtype)
    tmp100 = tl.where(tmp75, tmp98, tmp99)
    tmp101 = tl.where(tmp75, tmp100, tmp5)
    tmp102 = tmp70 + tmp101
    tmp103 = -tmp102
    tmp106 = tl.full([1, 1], 1e-38, tl.float32)
    tmp107 = tl.maximum(tmp105, tmp106, tl.PropagateNan.ALL)
    tmp108 = tl.sqrt_rn(tmp107)
    tmp109 = (tmp104 / tmp108)
    tmp110 = (tmp109 / tmp108)
    tmp111 = tmp103 * tmp110
    tmp112 = tl.broadcast_to(tmp111, [XBLOCK, R0_BLOCK])
    tmp114 = tl.where(r0_mask & xmask, tmp112, 0)
    tmp115 = tl.sum(tmp114, 1)[:, None].to(tl.float32)
    tmp116 = (tmp102 / tmp108)
    tmp117 = tmp105 > tmp106
    tmp118 = tl.full([1, 1], 2.0, tl.float32)
    tmp119 = tmp108 * tmp118
    tmp120 = (tmp115 / tmp119)
    tmp121 = tl.where(tmp117, tmp120, tmp5)
    tmp122 = tmp104 * tmp118
    tmp123 = tmp121 * tmp122
    tmp124 = tmp116 + tmp123
    tl.store(in_out_ptr0 + (r0_7 + 8*x6), tmp124, r0_mask & xmask)
