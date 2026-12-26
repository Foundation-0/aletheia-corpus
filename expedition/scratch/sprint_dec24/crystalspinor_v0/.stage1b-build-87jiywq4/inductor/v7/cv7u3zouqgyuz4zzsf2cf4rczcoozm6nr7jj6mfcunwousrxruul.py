
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_31', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 524288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_31(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x6 = (xindex % 512)
    x7 = xindex // 512
    x4 = ((xindex // 512) % 2)
    x9 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x5 = xindex // 1024
    x10 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x6 + 1024*x7), None)
    tmp1 = (x4).to(tl.int64)
    tmp2 = (tmp1).to(tl.int64)
    tmp3 = tl.full([1], 1, tl.int64)
    tmp4 = tmp2 < tmp3
    tmp5 = (x9).to(tl.int32)
    tmp6 = tl.full([1], 0, tl.int64)
    tmp7 = tmp5 >= tmp6
    tmp8 = (x9).to(tl.int64)
    tmp9 = (tmp8).to(tl.int64)
    tmp10 = tl.full([1], 2, tl.int64)
    tmp11 = tmp9 < tmp10
    tmp12 = tmp11 & tmp4
    tmp13 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp12, eviction_policy='evict_last', other=0.0)
    tmp14 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp12, eviction_policy='evict_last', other=0.0)
    tmp15 = tmp13 + tmp14
    tmp16 = tl.full(tmp15.shape, 0.0, tmp15.dtype)
    tmp17 = tl.where(tmp12, tmp15, tmp16)
    tmp18 = tmp5 >= tmp10
    tmp19 = tl.full([1], 4, tl.int64)
    tmp20 = tmp5 < tmp19
    tmp21 = tmp18 & tmp4
    tmp22 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp21, eviction_policy='evict_last', other=0.0)
    tmp23 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp21, eviction_policy='evict_last', other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tl.where(tmp11, tmp17, tmp26)
    tmp28 = tl.full(tmp27.shape, 0.0, tmp27.dtype)
    tmp29 = tl.where(tmp4, tmp27, tmp28)
    tmp30 = tl.full([1], 0.0, tl.float32)
    tmp31 = tl.where(tmp4, tmp29, tmp30)
    tmp32 = tmp0 + tmp31
    tl.store(out_ptr0 + (x10), tmp32, None)
