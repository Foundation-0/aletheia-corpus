
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_mul_neg_pow_stack_3', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 28, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1572864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_mul_neg_pow_stack_3(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 * tmp8
    tmp10 = tl.load(in_ptr2 + (x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.load(in_ptr3 + (4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp12 = tmp10 * tmp11
    tmp13 = tmp9 + tmp12
    tmp14 = tl.load(in_ptr4 + (x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp15 = tl.load(in_ptr5 + (x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 + tmp15
    tmp17 = tl.load(in_ptr6 + (4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.full([1], 2.0, tl.float32)
    tmp19 = tmp17 * tmp18
    tmp20 = tmp16 * tmp19
    tmp21 = tmp13 + tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp6, tmp21, tmp22)
    tmp24 = tmp4 >= tmp5
    tmp25 = tl.full([1], 2, tl.int64)
    tmp26 = tmp4 < tmp25
    tmp27 = tmp24 & tmp26
    tmp28 = tl.load(in_ptr0 + (x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp29 = -tmp28
    tmp30 = tl.load(in_ptr3 + (4*x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp31 = tmp29 * tmp30
    tmp32 = tl.load(in_ptr2 + (x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp33 = tl.load(in_ptr1 + (4*x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp34 = tmp32 * tmp33
    tmp35 = tmp31 + tmp34
    tmp36 = tl.load(in_ptr4 + (x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp37 = tl.load(in_ptr5 + (x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp38 = tmp36 + tmp37
    tmp39 = tl.load(in_ptr7 + (4*x1), tmp27, eviction_policy='evict_last', other=0.0)
    tmp40 = tl.full([1], 2.0, tl.float32)
    tmp41 = tmp39 * tmp40
    tmp42 = tmp38 * tmp41
    tmp43 = tmp35 + tmp42
    tmp44 = tl.full(tmp43.shape, 0.0, tmp43.dtype)
    tmp45 = tl.where(tmp27, tmp43, tmp44)
    tmp46 = tmp4 >= tmp25
    tmp47 = tl.full([1], 3, tl.int64)
    tmp48 = tmp4 < tmp47
    tmp49 = tmp46 & tmp48
    tmp50 = tl.load(in_ptr0 + (x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp51 = -tmp50
    tmp52 = tl.load(in_ptr7 + (4*x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp53 = tmp51 * tmp52
    tmp54 = tl.load(in_ptr2 + (x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp55 = tl.load(in_ptr6 + (4*x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp56 = tmp54 * tmp55
    tmp57 = tmp53 + tmp56
    tmp58 = tl.load(in_ptr4 + (x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp59 = -tmp58
    tmp60 = tl.load(in_ptr5 + (x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp61 = tmp59 + tmp60
    tmp62 = tl.load(in_ptr3 + (4*x1), tmp49, eviction_policy='evict_last', other=0.0)
    tmp63 = tl.full([1], 2.0, tl.float32)
    tmp64 = tmp62 * tmp63
    tmp65 = tmp61 * tmp64
    tmp66 = tmp57 + tmp65
    tmp67 = tl.full(tmp66.shape, 0.0, tmp66.dtype)
    tmp68 = tl.where(tmp49, tmp66, tmp67)
    tmp69 = tmp0 >= tmp47
    tmp70 = tl.full([1], 4, tl.int64)
    tmp71 = tmp0 < tmp70
    tmp72 = tl.load(in_ptr0 + (x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp73 = tl.load(in_ptr6 + (4*x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp74 = tmp72 * tmp73
    tmp75 = tl.load(in_ptr2 + (x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp76 = tl.load(in_ptr7 + (4*x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp77 = tmp75 * tmp76
    tmp78 = tmp74 + tmp77
    tmp79 = tl.load(in_ptr4 + (x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp80 = -tmp79
    tmp81 = tl.load(in_ptr5 + (x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp82 = tmp80 + tmp81
    tmp83 = tl.load(in_ptr1 + (4*x1), tmp69, eviction_policy='evict_last', other=0.0)
    tmp84 = tl.full([1], 2.0, tl.float32)
    tmp85 = tmp83 * tmp84
    tmp86 = tmp82 * tmp85
    tmp87 = tmp78 + tmp86
    tmp88 = tl.full(tmp87.shape, 0.0, tmp87.dtype)
    tmp89 = tl.where(tmp69, tmp87, tmp88)
    tmp90 = tl.where(tmp49, tmp68, tmp89)
    tmp91 = tl.where(tmp27, tmp45, tmp90)
    tmp92 = tl.where(tmp6, tmp23, tmp91)
    tl.store(out_ptr0 + (x2), tmp92, None)
