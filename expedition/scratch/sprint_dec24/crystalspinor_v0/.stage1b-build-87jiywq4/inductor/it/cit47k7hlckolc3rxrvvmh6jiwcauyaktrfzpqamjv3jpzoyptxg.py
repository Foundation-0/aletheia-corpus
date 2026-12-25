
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
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_8', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 3, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 3072, 'r0_': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_8(in_out_ptr0, in_ptr0, in_ptr1, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 768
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
    x1 = ((xindex // 64) % 3)
    r0_3 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 192
    x4 = xindex
    tmp8 = tl.load(in_out_ptr0 + (r0_3 + 8*x4), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tl.load(in_ptr1 + (x4), xmask, eviction_policy='evict_last')
    tmp0 = (2 + 2*x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 7, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (1024 + r0_3 + 8*x0 + 1024*x1 + 3584*x2), r0_mask & tmp3 & xmask, eviction_policy='evict_first', other=0.0)
    tmp5 = tl.full([1, 1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = -tmp6
    tmp10 = tl.full([1, 1], 1e-38, tl.float32)
    tmp11 = tl.maximum(tmp9, tmp10, tl.PropagateNan.ALL)
    tmp12 = tl.sqrt_rn(tmp11)
    tmp13 = (tmp8 / tmp12)
    tmp14 = (tmp13 / tmp12)
    tmp15 = tmp7 * tmp14
    tmp16 = tl.broadcast_to(tmp15, [XBLOCK, R0_BLOCK])
    tmp18 = tl.where(r0_mask & xmask, tmp16, 0)
    tmp19 = tl.sum(tmp18, 1)[:, None].to(tl.float32)
    tmp20 = (tmp6 / tmp12)
    tmp21 = tmp9 > tmp10
    tmp22 = tl.full([1, 1], 2.0, tl.float32)
    tmp23 = tmp12 * tmp22
    tmp24 = (tmp19 / tmp23)
    tmp25 = tl.where(tmp21, tmp24, tmp5)
    tmp26 = tmp8 * tmp22
    tmp27 = tmp25 * tmp26
    tmp28 = tmp20 + tmp27
    tl.store(in_out_ptr0 + (r0_3 + 8*x4), tmp28, r0_mask & xmask)
