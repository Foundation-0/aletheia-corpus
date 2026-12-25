
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_out_ptr1': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_mul_neg_select_squeeze_sum_unsqueeze_view_43', 'mutated_arg_names': ['in_out_ptr0', 'in_out_ptr1'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 14, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2097152}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_mul_neg_select_squeeze_sum_unsqueeze_view_43(in_out_ptr0, in_out_ptr1, in_ptr0, in_ptr1, in_ptr2, in_ptr3, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 2)
    x1 = xindex // 2
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + 2*x0 + 8*x1), None, eviction_policy='evict_last')
    tmp2 = tl.load(in_ptr1 + (2*x1), None, eviction_policy='evict_last')
    tmp4 = tl.load(in_ptr0 + (2*x0 + 8*x1), None, eviction_policy='evict_last')
    tmp7 = tl.load(in_ptr1 + (1 + 2*x1), None, eviction_policy='evict_last')
    tmp11 = tl.load(in_ptr2 + (4*x1), None, eviction_policy='evict_last')
    tmp13 = tl.load(in_ptr0 + (5 + 2*x0 + 8*x1), None, eviction_policy='evict_last')
    tmp16 = tl.load(in_ptr0 + (1 + 2*x0 + 8*x1), None, eviction_policy='evict_last')
    tmp22 = tl.load(in_ptr2 + (2 + 4*x1), None, eviction_policy='evict_last')
    tmp25 = tl.load(in_ptr0 + (4 + x0 + 8*x1), None)
    tmp28 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp34 = tl.load(in_ptr0 + (6 + x0 + 8*x1), None)
    tmp37 = tl.load(in_ptr0 + (2 + x0 + 8*x1), None)
    tmp46 = tl.load(in_ptr3 + (4*x1), None, eviction_policy='evict_last')
    tmp49 = tl.load(in_ptr3 + (2 + 4*x1), None, eviction_policy='evict_last')
    tmp1 = -tmp0
    tmp3 = tmp1 * tmp2
    tmp5 = -tmp4
    tmp6 = -tmp5
    tmp8 = tmp6 * tmp7
    tmp9 = tmp3 + tmp8
    tmp10 = -tmp9
    tmp12 = tmp10 * tmp11
    tmp14 = -tmp13
    tmp15 = tmp14 * tmp2
    tmp17 = -tmp16
    tmp18 = -tmp17
    tmp19 = tmp18 * tmp7
    tmp20 = tmp15 + tmp19
    tmp21 = -tmp20
    tmp23 = tmp21 * tmp22
    tmp24 = tmp12 + tmp23
    tmp26 = -tmp25
    tmp27 = tmp26 * tmp2
    tmp29 = -tmp28
    tmp30 = -tmp29
    tmp31 = tmp30 * tmp7
    tmp32 = tmp27 + tmp31
    tmp33 = tmp32 * tmp11
    tmp35 = -tmp34
    tmp36 = tmp35 * tmp2
    tmp38 = -tmp37
    tmp39 = -tmp38
    tmp40 = tmp39 * tmp7
    tmp41 = tmp36 + tmp40
    tmp42 = tmp41 * tmp22
    tmp43 = tmp33 + tmp42
    tmp44 = tmp24 + tmp43
    tmp45 = -tmp32
    tmp47 = tmp45 * tmp46
    tmp48 = -tmp41
    tmp50 = tmp48 * tmp49
    tmp51 = tmp47 + tmp50
    tmp52 = tmp9 * tmp46
    tmp53 = tmp20 * tmp49
    tmp54 = tmp52 + tmp53
    tmp55 = tmp51 + tmp54
    tmp56 = tmp26 * tmp7
    tmp57 = tmp29 * tmp2
    tmp58 = tmp56 + tmp57
    tmp59 = tmp58 * tmp11
    tmp60 = tmp35 * tmp7
    tmp61 = tmp38 * tmp2
    tmp62 = tmp60 + tmp61
    tmp63 = tmp62 * tmp22
    tmp64 = tmp59 + tmp63
    tmp65 = tmp55 + tmp64
    tmp66 = tmp1 * tmp7
    tmp67 = tmp5 * tmp2
    tmp68 = tmp66 + tmp67
    tmp69 = tmp68 * tmp11
    tmp70 = tmp14 * tmp7
    tmp71 = tmp17 * tmp2
    tmp72 = tmp70 + tmp71
    tmp73 = tmp72 * tmp22
    tmp74 = tmp69 + tmp73
    tmp75 = tmp65 + tmp74
    tmp76 = tmp58 * tmp46
    tmp77 = tmp62 * tmp49
    tmp78 = tmp76 + tmp77
    tmp79 = tmp44 + tmp78
    tmp80 = tmp68 * tmp46
    tmp81 = tmp72 * tmp49
    tmp82 = tmp80 + tmp81
    tmp83 = tmp79 + tmp82
    tl.store(in_out_ptr0 + (x2), tmp75, None)
    tl.store(in_out_ptr1 + (x2), tmp83, None)
