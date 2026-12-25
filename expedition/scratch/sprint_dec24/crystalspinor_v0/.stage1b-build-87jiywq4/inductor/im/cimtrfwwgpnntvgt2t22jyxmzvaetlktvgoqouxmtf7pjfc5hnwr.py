
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_mul_neg_select_sub_sum_unsqueeze_view_41', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 12, 'num_store': 4, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1048576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_mul_neg_select_sub_sum_unsqueeze_view_41(in_ptr0, in_ptr1, in_ptr2, out_ptr0, out_ptr1, out_ptr2, out_ptr3, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + 8*x0), None, eviction_policy='evict_last')
    tmp2 = tl.load(in_ptr1 + (4*x0), None, eviction_policy='evict_last')
    tmp3 = tl.load(in_ptr2 + (4*x0), None, eviction_policy='evict_last')
    tmp8 = tl.load(in_ptr0 + (5 + 8*x0), None, eviction_policy='evict_last')
    tmp10 = tl.load(in_ptr2 + (2 + 4*x0), None, eviction_policy='evict_last')
    tmp12 = tl.load(in_ptr1 + (2 + 4*x0), None, eviction_policy='evict_last')
    tmp17 = tl.load(in_ptr0 + (6 + 8*x0), None, eviction_policy='evict_last')
    tmp24 = tl.load(in_ptr0 + (7 + 8*x0), None, eviction_policy='evict_last')
    tmp50 = tl.load(in_ptr0 + (8*x0), None, eviction_policy='evict_last')
    tmp54 = tl.load(in_ptr0 + (1 + 8*x0), None, eviction_policy='evict_last')
    tmp59 = tl.load(in_ptr0 + (2 + 8*x0), None, eviction_policy='evict_last')
    tmp64 = tl.load(in_ptr0 + (3 + 8*x0), None, eviction_policy='evict_last')
    tmp1 = -tmp0
    tmp4 = tmp2 * tmp3
    tmp5 = tmp3 * tmp2
    tmp6 = tmp4 - tmp5
    tmp7 = tmp1 * tmp6
    tmp9 = -tmp8
    tmp11 = tmp2 * tmp10
    tmp13 = tmp3 * tmp12
    tmp14 = tmp11 - tmp13
    tmp15 = tmp9 * tmp14
    tmp16 = tmp7 + tmp15
    tmp18 = -tmp17
    tmp19 = tmp12 * tmp3
    tmp20 = tmp10 * tmp2
    tmp21 = tmp19 - tmp20
    tmp22 = tmp18 * tmp21
    tmp23 = tmp16 + tmp22
    tmp25 = -tmp24
    tmp26 = tmp12 * tmp10
    tmp27 = tmp10 * tmp12
    tmp28 = tmp26 - tmp27
    tmp29 = tmp25 * tmp28
    tmp30 = tmp23 + tmp29
    tmp31 = tmp3 * tmp3
    tmp32 = tmp2 * tmp2
    tmp33 = tmp31 + tmp32
    tmp34 = tmp1 * tmp33
    tmp35 = tmp3 * tmp10
    tmp36 = tmp2 * tmp12
    tmp37 = tmp35 + tmp36
    tmp38 = tmp9 * tmp37
    tmp39 = tmp34 + tmp38
    tmp40 = tmp10 * tmp3
    tmp41 = tmp12 * tmp2
    tmp42 = tmp40 + tmp41
    tmp43 = tmp18 * tmp42
    tmp44 = tmp39 + tmp43
    tmp45 = tmp10 * tmp10
    tmp46 = tmp12 * tmp12
    tmp47 = tmp45 + tmp46
    tmp48 = tmp25 * tmp47
    tmp49 = tmp44 + tmp48
    tmp51 = -tmp50
    tmp52 = -tmp51
    tmp53 = tmp52 * tmp6
    tmp55 = -tmp54
    tmp56 = -tmp55
    tmp57 = tmp56 * tmp14
    tmp58 = tmp53 + tmp57
    tmp60 = -tmp59
    tmp61 = -tmp60
    tmp62 = tmp61 * tmp21
    tmp63 = tmp58 + tmp62
    tmp65 = -tmp64
    tmp66 = -tmp65
    tmp67 = tmp66 * tmp28
    tmp68 = tmp63 + tmp67
    tmp69 = tmp51 * tmp33
    tmp70 = tmp55 * tmp37
    tmp71 = tmp69 + tmp70
    tmp72 = tmp60 * tmp42
    tmp73 = tmp71 + tmp72
    tmp74 = tmp65 * tmp47
    tmp75 = tmp73 + tmp74
    tl.store(out_ptr0 + (x0), tmp30, None)
    tl.store(out_ptr1 + (x0), tmp49, None)
    tl.store(out_ptr2 + (x0), tmp68, None)
    tl.store(out_ptr3 + (x0), tmp75, None)
