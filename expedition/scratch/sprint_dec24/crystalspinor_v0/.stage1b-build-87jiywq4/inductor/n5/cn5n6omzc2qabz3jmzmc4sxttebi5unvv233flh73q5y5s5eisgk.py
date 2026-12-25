
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 2048, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'in_ptr13': '*fp32', 'in_ptr14': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]], (15,): [['tt.divisibility', 16]], (16,): [['tt.divisibility', 16]], (17,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_mul_neg_select_slice_slice_backward_sqrt_stack_sum_view_19', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 15, 'num_store': 2, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 24576, 'r0_': 434176}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_mul_neg_select_slice_slice_backward_sqrt_stack_sum_view_19(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, in_ptr13, in_ptr14, out_ptr0, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 2048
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
    x1 = ((xindex // 64) % 8)
    r0_7 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 512
    x8 = xindex
    r0_9 = r0_index // 2
    r0_3 = (r0_index % 2)
    r0_4 = ((r0_index // 2) % 2)
    r0_5 = r0_index // 4
    x6 = xindex // 64
    tmp113 = tl.load(in_ptr13 + (r0_7 + 8*x0 + 8192*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp114 = tl.load(in_ptr14 + (x8), xmask, eviction_policy='evict_last')
    tmp0 = (x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = (tl.broadcast_to(2*x1, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp5 = (tmp4).to(tl.int64)
    tmp6 = tl.full([1, 1], 7, tl.int64)
    tmp7 = tmp5 < tmp6
    tmp8 = tmp7 & tmp3
    tmp9 = tl.load(in_ptr0 + (r0_7 + 8*x0 + 1024*x1 + 3584*x2), r0_mask & tmp8 & xmask, eviction_policy='evict_first', other=0.0)
    tmp10 = tl.full([1, 1], 0.0, tl.float32)
    tmp11 = tl.where(tmp7, tmp9, tmp10)
    tmp12 = tl.full(tmp11.shape, 0.0, tmp11.dtype)
    tmp13 = tl.where(tmp3, tmp11, tmp12)
    tmp14 = tl.full([1, 1], 0.0, tl.float32)
    tmp15 = tl.where(tmp3, tmp13, tmp14)
    tmp16 = tl.full([1, 1], 2, tl.int64)
    tmp17 = tmp1 >= tmp16
    tmp18 = (((x8 // 64) % 2)).to(tl.int64)
    tmp19 = (tmp18).to(tl.int64)
    tmp20 = tl.full([1, 1], 0, tl.int64)
    tmp21 = tmp19 == tmp20
    tmp22 = tmp17 & tmp21
    tmp23 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp24 = tl.full([1, 1], 0, tl.int64)
    tmp25 = tmp23 >= tmp24
    tmp26 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp27 = (tmp26).to(tl.int64)
    tmp28 = tl.full([1, 1], 2, tl.int64)
    tmp29 = tmp27 < tmp28
    tmp30 = tmp29 & tmp22
    tmp31 = tl.load(in_ptr1 + ((-256) + r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 768*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_first', other=0.0)
    tmp32 = tl.load(in_ptr2 + ((-256) + r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 768*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_first', other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tmp23 >= tmp28
    tmp37 = tl.full([1, 1], 4, tl.int64)
    tmp38 = tmp23 < tmp37
    tmp39 = tmp36 & tmp22
    tmp40 = tl.load(in_ptr3 + ((-256) + r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 768*x2), r0_mask & tmp39 & xmask, eviction_policy='evict_first', other=0.0)
    tmp41 = tl.load(in_ptr4 + ((-256) + r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 768*x2), r0_mask & tmp39 & xmask, eviction_policy='evict_first', other=0.0)
    tmp42 = tmp40 + tmp41
    tmp43 = tl.full(tmp42.shape, 0.0, tmp42.dtype)
    tmp44 = tl.where(tmp39, tmp42, tmp43)
    tmp45 = tl.where(tmp29, tmp35, tmp44)
    tmp46 = tl.full(tmp45.shape, 0.0, tmp45.dtype)
    tmp47 = tl.where(tmp22, tmp45, tmp46)
    tmp48 = tl.where(tmp22, tmp47, tmp14)
    tmp49 = tmp15 + tmp48
    tmp50 = tl.full([1, 1], 7, tl.int64)
    tmp51 = tmp1 < tmp50
    tmp52 = tmp51 & tmp21
    tmp53 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp54 = tl.full([1, 1], 0, tl.int64)
    tmp55 = tmp53 >= tmp54
    tmp56 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp57 = (tmp56).to(tl.int64)
    tmp58 = tl.full([1, 1], 2, tl.int64)
    tmp59 = tmp57 < tmp58
    tmp60 = tmp59 & tmp52
    tmp61 = tl.load(in_ptr5 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 1024*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp62 = tl.load(in_ptr6 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 1024*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp63 = tmp61 + tmp62
    tmp64 = tl.full(tmp63.shape, 0.0, tmp63.dtype)
    tmp65 = tl.where(tmp60, tmp63, tmp64)
    tmp66 = tmp53 >= tmp58
    tmp67 = tl.full([1, 1], 4, tl.int64)
    tmp68 = tmp53 < tmp67
    tmp69 = tmp66 & tmp52
    tmp70 = tl.load(in_ptr7 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 1024*x2), r0_mask & tmp69 & xmask, eviction_policy='evict_first', other=0.0)
    tmp71 = tl.load(in_ptr8 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 1024*x2), r0_mask & tmp69 & xmask, eviction_policy='evict_first', other=0.0)
    tmp72 = tmp70 + tmp71
    tmp73 = tl.full(tmp72.shape, 0.0, tmp72.dtype)
    tmp74 = tl.where(tmp69, tmp72, tmp73)
    tmp75 = tl.where(tmp59, tmp65, tmp74)
    tmp76 = tl.full(tmp75.shape, 0.0, tmp75.dtype)
    tmp77 = tl.where(tmp52, tmp75, tmp76)
    tmp78 = tl.where(tmp52, tmp77, tmp14)
    tmp79 = tmp49 + tmp78
    tmp80 = tmp1 >= tmp2
    tmp81 = ((((-1) + x1) % 2)).to(tl.int64)
    tmp82 = (tmp81).to(tl.int64)
    tmp83 = tmp82 == tmp20
    tmp84 = tmp80 & tmp83
    tmp85 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp86 = tl.full([1, 1], 0, tl.int64)
    tmp87 = tmp85 >= tmp86
    tmp88 = (tl.broadcast_to(r0_9, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp89 = (tmp88).to(tl.int64)
    tmp90 = tl.full([1, 1], 2, tl.int64)
    tmp91 = tmp89 < tmp90
    tmp92 = tmp91 & tmp84
    tmp93 = tl.load(in_ptr9 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 1024*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp94 = tl.load(in_ptr10 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 1024*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tmp85 >= tmp90
    tmp99 = tl.full([1, 1], 4, tl.int64)
    tmp100 = tmp85 < tmp99
    tmp101 = tmp98 & tmp84
    tmp102 = tl.load(in_ptr11 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 1024*x2), r0_mask & tmp101 & xmask, eviction_policy='evict_first', other=0.0)
    tmp103 = tl.load(in_ptr12 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 1024*x2), r0_mask & tmp101 & xmask, eviction_policy='evict_first', other=0.0)
    tmp104 = tmp102 + tmp103
    tmp105 = tl.full(tmp104.shape, 0.0, tmp104.dtype)
    tmp106 = tl.where(tmp101, tmp104, tmp105)
    tmp107 = tl.where(tmp91, tmp97, tmp106)
    tmp108 = tl.full(tmp107.shape, 0.0, tmp107.dtype)
    tmp109 = tl.where(tmp84, tmp107, tmp108)
    tmp110 = tl.where(tmp84, tmp109, tmp14)
    tmp111 = tmp79 + tmp110
    tmp112 = -tmp111
    tmp115 = tl.full([1, 1], 1e-38, tl.float32)
    tmp116 = tl.maximum(tmp114, tmp115, tl.PropagateNan.ALL)
    tmp117 = tl.sqrt_rn(tmp116)
    tmp118 = (tmp113 / tmp117)
    tmp119 = (tmp118 / tmp117)
    tmp120 = tmp112 * tmp119
    tmp121 = tl.broadcast_to(tmp120, [XBLOCK, R0_BLOCK])
    tmp123 = tl.where(r0_mask & xmask, tmp121, 0)
    tmp124 = tl.sum(tmp123, 1)[:, None].to(tl.float32)
    tl.store(in_out_ptr0 + (r0_7 + 8*x8), tmp111, r0_mask & xmask)
    tl.store(out_ptr0 + (x8), tmp124, xmask)
