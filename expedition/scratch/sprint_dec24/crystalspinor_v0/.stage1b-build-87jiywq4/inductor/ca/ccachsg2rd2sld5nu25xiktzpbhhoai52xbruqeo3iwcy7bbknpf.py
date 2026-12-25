
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_div_gt_mul_neg_pow_scalar_tensor_select_sub_where_2', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 7, 'num_store': 4, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1048576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_div_gt_mul_neg_pow_scalar_tensor_select_sub_where_2(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr1, out_ptr2, out_ptr3, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = xindex
    tmp0 = tl.load(in_ptr0 + (4*x0), None, eviction_policy='evict_last')
    tmp2 = tl.load(in_ptr1 + (4*x0), None, eviction_policy='evict_last')
    tmp5 = tl.load(in_ptr2 + (4*x0), None, eviction_policy='evict_last')
    tmp7 = tl.load(in_ptr3 + (4*x0), None, eviction_policy='evict_last')
    tmp13 = tl.load(in_ptr4 + (2 + 3*x0), None, eviction_policy='evict_last')
    tmp24 = tl.load(in_ptr4 + (1 + 3*x0), None, eviction_policy='evict_last')
    tmp37 = tl.load(in_ptr4 + (3*x0), None, eviction_policy='evict_last')
    tmp1 = tmp0 * tmp0
    tmp3 = tmp2 * tmp2
    tmp4 = tmp1 + tmp3
    tmp6 = tmp5 * tmp5
    tmp8 = tmp7 * tmp7
    tmp9 = tmp6 + tmp8
    tmp10 = tmp4 + tmp9
    tmp11 = tl.full([1], 1e-30, tl.float32)
    tmp12 = tmp10 > tmp11
    tmp14 = tl.full([1], 0.0, tl.float32)
    tmp15 = tl.where(tmp12, tmp13, tmp14)
    tmp16 = tl.full([1], 1.0, tl.float32)
    tmp17 = tl.where(tmp12, tmp10, tmp16)
    tmp18 = (tmp15 / tmp17)
    tmp19 = -tmp15
    tmp20 = tmp4 - tmp9
    tmp21 = (tmp20 / tmp17)
    tmp22 = (tmp21 / tmp17)
    tmp23 = tmp19 * tmp22
    tmp25 = -tmp24
    tmp26 = tmp0 * tmp7
    tmp27 = tmp2 * tmp5
    tmp28 = tmp26 - tmp27
    tmp29 = tl.full([1], 2.0, tl.float32)
    tmp30 = tmp28 * tmp29
    tmp31 = (tmp30 / tmp17)
    tmp32 = (tmp31 / tmp17)
    tmp33 = tmp25 * tmp32
    tmp34 = tmp23 + tmp33
    tmp35 = (tmp24 / tmp17)
    tmp36 = tmp35 * tmp29
    tmp38 = (tmp37 / tmp17)
    tmp39 = tmp38 * tmp29
    tmp40 = -tmp37
    tmp41 = tmp0 * tmp5
    tmp42 = tmp2 * tmp7
    tmp43 = tmp41 + tmp42
    tmp44 = tmp43 * tmp29
    tmp45 = (tmp44 / tmp17)
    tmp46 = (tmp45 / tmp17)
    tmp47 = tmp40 * tmp46
    tmp48 = tmp34 + tmp47
    tmp49 = tl.where(tmp12, tmp48, tmp14)
    tl.store(out_ptr1 + (x0), tmp18, None)
    tl.store(out_ptr2 + (x0), tmp36, None)
    tl.store(out_ptr3 + (x0), tmp39, None)
    tl.store(in_out_ptr0 + (x0), tmp49, None)
