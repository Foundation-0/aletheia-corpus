
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 4096, 'r0_': 32},
    reduction_hint=ReductionHint.DEFAULT,
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_sum_unsqueeze_view_where_4', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 6, 'num_store': 4, 'num_reduction': 4, 'autotune_hints': (), 'tiling_scores': {'x': 1179648, 'r0_': 0}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_sum_unsqueeze_view_where_4(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, out_ptr2, out_ptr3, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 4096
    r0_numel = 32
    R0_BLOCK: tl.constexpr = 32
    rnumel = r0_numel
    RBLOCK: tl.constexpr = R0_BLOCK
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:, None]
    xmask = tl.full([XBLOCK], True, tl.int1)[:, None]
    r0_index = tl.arange(0, R0_BLOCK)[None, :]
    r0_offset = 0
    r0_mask = tl.full([R0_BLOCK], True, tl.int1)[None, :]
    roffset = r0_offset
    rindex = r0_index
    r0_5 = r0_index // 2
    x2 = ((xindex // 128) % 8)
    r0_4 = (r0_index % 2)
    x1 = ((xindex // 2) % 64)
    x3 = xindex // 1024
    x7 = xindex // 128
    x0 = (xindex % 2)
    x8 = xindex
    tmp3 = tl.load(in_ptr0 + (1 + 2*r0_4 + 4*x1 + 256*x3), None, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr1 + (1 + 2*r0_4 + 4*x1 + 256*r0_5 + 4096*x7), None, eviction_policy='evict_last')
    tmp8 = tl.load(in_ptr2 + (x0 + 2*r0_4 + 8*x1 + 512*r0_5 + 8192*x7), None, eviction_policy='evict_first')
    tmp13 = tl.load(in_ptr0 + (2*r0_4 + 4*x1 + 256*x3), None, eviction_policy='evict_last')
    tmp15 = tl.load(in_ptr1 + (2*r0_4 + 4*x1 + 256*r0_5 + 4096*x7), None, eviction_policy='evict_last')
    tmp22 = tl.load(in_ptr3 + (x0 + 2*r0_4 + 8*x1 + 512*r0_5 + 8192*x7), None, eviction_policy='evict_first')
    tmp0 = (r0_5 + 16*x2).to(tl.int32)
    tmp1 = tl.full([1, 1], 127, tl.int32)
    tmp2 = tmp0 == tmp1
    tmp4 = tl.full([1, 1], 0.0, tl.float32)
    tmp5 = tl.where(tmp2, tmp3, tmp4)
    tmp7 = tmp5 + tmp6
    tmp9 = tmp7 * tmp8
    tmp10 = tl.broadcast_to(tmp9, [XBLOCK, R0_BLOCK])
    tmp12 = tl.sum(tmp10, 1)[:, None].to(tl.float32)
    tmp14 = tl.where(tmp2, tmp13, tmp4)
    tmp16 = tmp14 + tmp15
    tmp17 = -tmp16
    tmp18 = tmp17 * tmp8
    tmp19 = tl.broadcast_to(tmp18, [XBLOCK, R0_BLOCK])
    tmp21 = tl.sum(tmp19, 1)[:, None].to(tl.float32)
    tmp23 = tmp7 * tmp22
    tmp24 = tl.broadcast_to(tmp23, [XBLOCK, R0_BLOCK])
    tmp26 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tmp27 = tmp16 * tmp22
    tmp28 = tl.broadcast_to(tmp27, [XBLOCK, R0_BLOCK])
    tmp30 = tl.sum(tmp28, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (x8), tmp12, None)
    tl.store(out_ptr1 + (x8), tmp21, None)
    tl.store(out_ptr2 + (x8), tmp26, None)
    tl.store(out_ptr3 + (x8), tmp30, None)
