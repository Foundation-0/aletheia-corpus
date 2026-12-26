
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_36', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 13, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1441792}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_36(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 4)
    x5 = xindex // 2048
    x6 = (xindex % 512)
    x7 = xindex
    x9 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    tmp0 = (x4).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (x6 + 1024*x4 + 2048*x5), tmp3, other=0.0)
    tmp5 = tl.full([1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = (((x7 // 512) % 2)).to(tl.int64)
    tmp10 = (tmp9).to(tl.int64)
    tmp11 = tl.full([1], 0, tl.int64)
    tmp12 = tmp10 == tmp11
    tmp13 = tmp8 & tmp12
    tmp14 = (x9).to(tl.int32)
    tmp15 = tl.full([1], 0, tl.int64)
    tmp16 = tmp14 >= tmp15
    tmp17 = (x9).to(tl.int64)
    tmp18 = (tmp17).to(tl.int64)
    tmp19 = tl.full([1], 2, tl.int64)
    tmp20 = tmp18 < tmp19
    tmp21 = tmp20 & tmp13
    tmp22 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp21, eviction_policy='evict_last', other=0.0)
    tmp23 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp21, eviction_policy='evict_last', other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tmp14 >= tmp19
    tmp28 = tl.full([1], 4, tl.int64)
    tmp29 = tmp14 < tmp28
    tmp30 = tmp27 & tmp13
    tmp31 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp30, eviction_policy='evict_last', other=0.0)
    tmp32 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp30, eviction_policy='evict_last', other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tl.where(tmp20, tmp26, tmp35)
    tmp37 = tl.full(tmp36.shape, 0.0, tmp36.dtype)
    tmp38 = tl.where(tmp13, tmp36, tmp37)
    tmp39 = tl.where(tmp13, tmp38, tmp5)
    tmp40 = tmp6 + tmp39
    tmp41 = tl.full([1], 3, tl.int64)
    tmp42 = tmp1 < tmp41
    tmp43 = tmp42 & tmp12
    tmp44 = (x9).to(tl.int32)
    tmp45 = tl.full([1], 0, tl.int64)
    tmp46 = tmp44 >= tmp45
    tmp47 = (x9).to(tl.int64)
    tmp48 = (tmp47).to(tl.int64)
    tmp49 = tl.full([1], 2, tl.int64)
    tmp50 = tmp48 < tmp49
    tmp51 = tmp50 & tmp43
    tmp52 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 512*x5), tmp51, other=0.0)
    tmp53 = tl.load(in_ptr6 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 512*x5), tmp51, other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tmp44 >= tmp49
    tmp58 = tl.full([1], 4, tl.int64)
    tmp59 = tmp44 < tmp58
    tmp60 = tmp57 & tmp43
    tmp61 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 512*x5), tmp60, other=0.0)
    tmp62 = tl.load(in_ptr8 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 512*x5), tmp60, other=0.0)
    tmp63 = tmp61 + tmp62
    tmp64 = tl.full(tmp63.shape, 0.0, tmp63.dtype)
    tmp65 = tl.where(tmp60, tmp63, tmp64)
    tmp66 = tl.where(tmp50, tmp56, tmp65)
    tmp67 = tl.full(tmp66.shape, 0.0, tmp66.dtype)
    tmp68 = tl.where(tmp43, tmp66, tmp67)
    tmp69 = tl.where(tmp43, tmp68, tmp5)
    tmp70 = tmp40 + tmp69
    tmp71 = tmp1 >= tmp2
    tmp72 = ((((-1) + x4) % 2)).to(tl.int64)
    tmp73 = (tmp72).to(tl.int64)
    tmp74 = tmp73 == tmp11
    tmp75 = tmp71 & tmp74
    tmp76 = (x9).to(tl.int32)
    tmp77 = tl.full([1], 0, tl.int64)
    tmp78 = tmp76 >= tmp77
    tmp79 = (x9).to(tl.int64)
    tmp80 = (tmp79).to(tl.int64)
    tmp81 = tl.full([1], 2, tl.int64)
    tmp82 = tmp80 < tmp81
    tmp83 = tmp82 & tmp75
    tmp84 = tl.load(in_ptr9 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 512*x5), tmp83, other=0.0)
    tmp85 = tl.load(in_ptr10 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 512*x5), tmp83, other=0.0)
    tmp86 = tmp84 + tmp85
    tmp87 = tl.full(tmp86.shape, 0.0, tmp86.dtype)
    tmp88 = tl.where(tmp83, tmp86, tmp87)
    tmp89 = tmp76 >= tmp81
    tmp90 = tl.full([1], 4, tl.int64)
    tmp91 = tmp76 < tmp90
    tmp92 = tmp89 & tmp75
    tmp93 = tl.load(in_ptr11 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 512*x5), tmp92, other=0.0)
    tmp94 = tl.load(in_ptr12 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 512*x5), tmp92, other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tl.where(tmp82, tmp88, tmp97)
    tmp99 = tl.full(tmp98.shape, 0.0, tmp98.dtype)
    tmp100 = tl.where(tmp75, tmp98, tmp99)
    tmp101 = tl.where(tmp75, tmp100, tmp5)
    tmp102 = tmp70 + tmp101
    tl.store(in_out_ptr0 + (x7), tmp102, None)
