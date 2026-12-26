
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_div_gt_mul_pow_scalar_tensor_stack_sub_unbind_view_where_66', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 12, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_div_gt_mul_pow_scalar_tensor_stack_sub_unbind_view_where_66(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 98304
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 3)
    x1 = xindex // 3
    x2 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr0 + (2 + 4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 * tmp8
    tmp10 = tl.load(in_ptr0 + (1 + 4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.load(in_ptr0 + (3 + 4*x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp12 = tmp10 * tmp11
    tmp13 = tmp9 + tmp12
    tmp14 = tl.full([1], 2.0, tl.float32)
    tmp15 = tmp13 * tmp14
    tmp16 = tmp7 * tmp7
    tmp17 = tmp10 * tmp10
    tmp18 = tmp16 + tmp17
    tmp19 = tmp8 * tmp8
    tmp20 = tmp11 * tmp11
    tmp21 = tmp19 + tmp20
    tmp22 = tmp18 + tmp21
    tmp23 = tl.full([1], 1e-30, tl.float32)
    tmp24 = tmp22 > tmp23
    tmp25 = tl.full([1], 1.0, tl.float32)
    tmp26 = tl.where(tmp24, tmp22, tmp25)
    tmp27 = (tmp15 / tmp26)
    tmp28 = tl.full(tmp27.shape, 0.0, tmp27.dtype)
    tmp29 = tl.where(tmp6, tmp27, tmp28)
    tmp30 = tmp4 >= tmp5
    tmp31 = tl.full([1], 2, tl.int64)
    tmp32 = tmp4 < tmp31
    tmp33 = tmp30 & tmp32
    tmp34 = tl.load(in_ptr0 + (4*x1), tmp33, eviction_policy='evict_last', other=0.0)
    tmp35 = tl.load(in_ptr0 + (3 + 4*x1), tmp33, eviction_policy='evict_last', other=0.0)
    tmp36 = tmp34 * tmp35
    tmp37 = tl.load(in_ptr0 + (1 + 4*x1), tmp33, eviction_policy='evict_last', other=0.0)
    tmp38 = tl.load(in_ptr0 + (2 + 4*x1), tmp33, eviction_policy='evict_last', other=0.0)
    tmp39 = tmp37 * tmp38
    tmp40 = tmp36 - tmp39
    tmp41 = tl.full([1], 2.0, tl.float32)
    tmp42 = tmp40 * tmp41
    tmp43 = tmp34 * tmp34
    tmp44 = tmp37 * tmp37
    tmp45 = tmp43 + tmp44
    tmp46 = tmp38 * tmp38
    tmp47 = tmp35 * tmp35
    tmp48 = tmp46 + tmp47
    tmp49 = tmp45 + tmp48
    tmp50 = tl.full([1], 1e-30, tl.float32)
    tmp51 = tmp49 > tmp50
    tmp52 = tl.full([1], 1.0, tl.float32)
    tmp53 = tl.where(tmp51, tmp49, tmp52)
    tmp54 = (tmp42 / tmp53)
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp33, tmp54, tmp55)
    tmp57 = tmp0 >= tmp31
    tmp58 = tl.full([1], 3, tl.int64)
    tmp59 = tmp0 < tmp58
    tmp60 = tl.load(in_ptr0 + (4*x1), tmp57, eviction_policy='evict_last', other=0.0)
    tmp61 = tmp60 * tmp60
    tmp62 = tl.load(in_ptr0 + (1 + 4*x1), tmp57, eviction_policy='evict_last', other=0.0)
    tmp63 = tmp62 * tmp62
    tmp64 = tmp61 + tmp63
    tmp65 = tl.load(in_ptr0 + (2 + 4*x1), tmp57, eviction_policy='evict_last', other=0.0)
    tmp66 = tmp65 * tmp65
    tmp67 = tl.load(in_ptr0 + (3 + 4*x1), tmp57, eviction_policy='evict_last', other=0.0)
    tmp68 = tmp67 * tmp67
    tmp69 = tmp66 + tmp68
    tmp70 = tmp64 + tmp69
    tmp71 = tl.full([1], 1e-30, tl.float32)
    tmp72 = tmp70 > tmp71
    tmp73 = tmp64 - tmp69
    tmp74 = tl.full([1], 1.0, tl.float32)
    tmp75 = tl.where(tmp72, tmp70, tmp74)
    tmp76 = (tmp73 / tmp75)
    tmp77 = tl.where(tmp72, tmp76, tmp74)
    tmp78 = tl.full(tmp77.shape, 0.0, tmp77.dtype)
    tmp79 = tl.where(tmp57, tmp77, tmp78)
    tmp80 = tl.where(tmp33, tmp56, tmp79)
    tmp81 = tl.where(tmp6, tmp29, tmp80)
    tl.store(out_ptr0 + (x2), tmp81, None)
