# AOT ID: ['0_backward']
from ctypes import c_void_p, c_long, c_int
import torch
import math
import random
import os
import tempfile
from math import inf, nan
from cmath import nanj
from torch._inductor.hooks import run_intermediate_hooks
from torch._inductor.utils import maybe_profile
from torch._inductor.codegen.memory_planning import _align as align
from torch import device, empty_strided
from torch._inductor.async_compile import AsyncCompile
from torch._inductor.select_algorithm import extern_kernels
from torch._C._dynamo.guards import copy_if_misaligned
import triton
import triton.language as tl
from torch._inductor.runtime.triton_heuristics import start_graph, end_graph
from torch._C import _cuda_getCurrentRawStream as get_raw_stream

aten = torch.ops.aten
inductor_ops = torch.ops.inductor
_quantized = torch.ops._quantized
assert_size_stride = torch._C._dynamo.guards.assert_size_stride
assert_size_stride_grouped = torch._C._dynamo.guards.assert_size_stride_grouped
assert_alignment = torch._C._dynamo.guards.assert_alignment
empty_strided_cpu = torch._C._dynamo.guards._empty_strided_cpu
empty_strided_cpu_pinned = torch._C._dynamo.guards._empty_strided_cpu_pinned
empty_strided_cuda = torch._C._dynamo.guards._empty_strided_cuda
empty_strided_xpu = torch._C._dynamo.guards._empty_strided_xpu
empty_strided_mtia = torch._C._dynamo.guards._empty_strided_mtia
reinterpret_tensor = torch._C._dynamo.guards._reinterpret_tensor
alloc_from_pool = torch.ops.inductor._alloc_from_pool
async_compile = AsyncCompile()
empty_strided_p2p = torch._C._distributed_c10d._SymmetricMemory.empty_strided_p2p


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/nv/cnvquophtfpeesvww2a5cmnrcz25zt7tkihx7jjtwvnovsu7qpgd.py
# Topologically Sorted Source Nodes: [neg_1, square_12, sum_13, clamp_min_8, sqrt_8, div_12, div_13, mul_22, sum_14], Original ATen: [aten.neg, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul]
# Source node to ATen node mapping:
#   clamp_min_8 => clamp_min_8
#   div_12 => div_12
#   div_13 => div_13
#   mul_22 => mul_22
#   neg_1 => neg_1
#   sqrt_8 => sqrt_8
#   square_12 => pow_13
#   sum_13 => sum_13
#   sum_14 => sum_14
# Graph fragment:
#   %tangents_2 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0" = PlaceHolder[target=tangents_2]
#   %select_3 : Tensor "f32[4, 64, 2, 2][32768, 4, 2, 1]cuda:0" = PlaceHolder[target=select_3]
#   %neg_1 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%tangents_2,), kwargs = {})
#   %pow_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 2), kwargs = {})
#   %sum_13 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_13, [-2, -1], True), kwargs = {})
#   %clamp_min_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_13, 1e-38), kwargs = {})
#   %sqrt_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_8,), kwargs = {})
#   %div_12 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_3, %sqrt_8), kwargs = {})
#   %div_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_12, %sqrt_8), kwargs = {})
#   %mul_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_1, %div_13), kwargs = {})
#   %sum_14 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_22, [2, 3], True), kwargs = {})
#   return %sum_14
triton_poi_fused_clamp_min_div_mul_neg_pow_sqrt_sum_0 = async_compile.triton('triton_poi_fused_clamp_min_div_mul_neg_pow_sqrt_sum_0', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 256}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_div_mul_neg_pow_sqrt_sum_0', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 8, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2048}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_div_mul_neg_pow_sqrt_sum_0(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 256
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x2 = xindex
    x0 = (xindex % 64)
    x1 = xindex // 64
    tmp0 = tl.load(in_ptr0 + (4*x2), xmask, eviction_policy='evict_last')
    tmp2 = tl.load(in_ptr1 + (4*x0 + 32768*x1), xmask, eviction_policy='evict_last')
    tmp4 = tl.load(in_ptr1 + (1 + 4*x0 + 32768*x1), xmask, eviction_policy='evict_last')
    tmp7 = tl.load(in_ptr1 + (2 + 4*x0 + 32768*x1), xmask, eviction_policy='evict_last')
    tmp10 = tl.load(in_ptr1 + (3 + 4*x0 + 32768*x1), xmask, eviction_policy='evict_last')
    tmp19 = tl.load(in_ptr0 + (1 + 4*x2), xmask, eviction_policy='evict_last')
    tmp25 = tl.load(in_ptr0 + (2 + 4*x2), xmask, eviction_policy='evict_last')
    tmp31 = tl.load(in_ptr0 + (3 + 4*x2), xmask, eviction_policy='evict_last')
    tmp1 = -tmp0
    tmp3 = tmp2 * tmp2
    tmp5 = tmp4 * tmp4
    tmp6 = tmp3 + tmp5
    tmp8 = tmp7 * tmp7
    tmp9 = tmp6 + tmp8
    tmp11 = tmp10 * tmp10
    tmp12 = tmp9 + tmp11
    tmp13 = tl.full([1], 1e-38, tl.float32)
    tmp14 = tl.maximum(tmp12, tmp13, tl.PropagateNan.ALL)
    tmp15 = tl.sqrt_rn(tmp14)
    tmp16 = (tmp2 / tmp15)
    tmp17 = (tmp16 / tmp15)
    tmp18 = tmp1 * tmp17
    tmp20 = -tmp19
    tmp21 = (tmp4 / tmp15)
    tmp22 = (tmp21 / tmp15)
    tmp23 = tmp20 * tmp22
    tmp24 = tmp18 + tmp23
    tmp26 = -tmp25
    tmp27 = (tmp7 / tmp15)
    tmp28 = (tmp27 / tmp15)
    tmp29 = tmp26 * tmp28
    tmp30 = tmp24 + tmp29
    tmp32 = -tmp31
    tmp33 = (tmp10 / tmp15)
    tmp34 = (tmp33 / tmp15)
    tmp35 = tmp32 * tmp34
    tmp36 = tmp30 + tmp35
    tl.store(out_ptr0 + (x2), tmp36, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/qk/cqkxydu547rtriqvx4mr4izcausllxftjfspshoazvmrheo3svq6.py
# Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add]
# Source node to ATen node mapping:
#   add_22 => add_22
#   clamp_min_8 => clamp_min_8
#   div_14 => div_14
#   div_15 => div_15
#   expand_112 => expand_112
#   full_default_2 => full_default_2
#   gt_1 => gt_1
#   mul_23 => mul_23
#   mul_24 => mul_24
#   mul_25 => mul_25
#   pow_14 => pow_14
#   sqrt_8 => sqrt_8
#   square_12 => pow_13
#   sum_13 => sum_13
#   where_2 => where_2
# Graph fragment:
#   %tangents_2 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0" = PlaceHolder[target=tangents_2]
#   %select_3 : Tensor "f32[4, 64, 2, 2][32768, 4, 2, 1]cuda:0" = PlaceHolder[target=select_3]
#   %sum_14 : Tensor "f32[4, 64, 1, 1][64, 1, 256, 256]cuda:0" = PlaceHolder[target=sum_14]
#   %pow_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 2), kwargs = {})
#   %sum_13 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_13, [-2, -1], True), kwargs = {})
#   %clamp_min_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_13, 1e-38), kwargs = {})
#   %sqrt_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_8,), kwargs = {})
#   %div_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%tangents_2, %sqrt_8), kwargs = {})
#   %mul_23 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_8, 2), kwargs = {})
#   %div_15 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_14, %mul_23), kwargs = {})
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %gt_1 : Tensor "b8[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_13, 1e-38), kwargs = {})
#   %where_2 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_1, %div_15, %full_default_2), kwargs = {})
#   %expand_112 : Tensor "f32[4, 64, 2, 2][64, 1, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_2, [4, 64, 2, 2]), kwargs = {})
#   %pow_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 1.0), kwargs = {})
#   %mul_24 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_14, 2.0), kwargs = {})
#   %mul_25 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_112, %mul_24), kwargs = {})
#   %add_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_14, %mul_25), kwargs = {})
#   return %add_22
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_1 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_1', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_1', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 7, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 17408}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_1(in_ptr0, in_ptr1, in_ptr2, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x3 = xindex
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x4 = xindex // 4
    x5 = (xindex % 256)
    tmp0 = tl.load(in_ptr0 + (x3), xmask)
    tmp1 = tl.load(in_ptr1 + (4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp3 = tl.load(in_ptr1 + (1 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr1 + (2 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp9 = tl.load(in_ptr1 + (3 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp17 = tl.load(in_ptr2 + (x4), xmask, eviction_policy='evict_last')
    tmp23 = tl.load(in_ptr1 + (x5 + 32768*x2), xmask)
    tmp2 = tmp1 * tmp1
    tmp4 = tmp3 * tmp3
    tmp5 = tmp2 + tmp4
    tmp7 = tmp6 * tmp6
    tmp8 = tmp5 + tmp7
    tmp10 = tmp9 * tmp9
    tmp11 = tmp8 + tmp10
    tmp12 = tl.full([1], 1e-38, tl.float32)
    tmp13 = tl.maximum(tmp11, tmp12, tl.PropagateNan.ALL)
    tmp14 = tl.sqrt_rn(tmp13)
    tmp15 = (tmp0 / tmp14)
    tmp16 = tmp11 > tmp12
    tmp18 = tl.full([1], 2.0, tl.float32)
    tmp19 = tmp14 * tmp18
    tmp20 = (tmp17 / tmp19)
    tmp21 = tl.full([1], 0.0, tl.float32)
    tmp22 = tl.where(tmp16, tmp20, tmp21)
    tmp24 = tmp23 * tmp18
    tmp25 = tmp22 * tmp24
    tmp26 = tmp15 + tmp25
    tl.store(out_ptr0 + (x3), tmp26, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ca/ccachsg2rd2sld5nu25xiktzpbhhoai52xbruqeo3iwcy7bbknpf.py
# Topologically Sorted Source Nodes: [full_default_2, select_4, select_5, select_6, square_8, square_9, upper, square_10, square_11, lower, norm, good, where_3, denom, sub_20, div_16, div_17, neg_2, mul_26, div_18, mul_19, mul_20, sub_19, mul_21, div_19, div_20, neg_4, mul_27, div_21, add_23, mul_28, mul_16, mul_17, add_21, mul_18, div_22, div_23, neg_6, mul_33, div_24, add_24, mul_34, where_4], Original ATen: [aten.scalar_tensor, aten.select, aten.pow, aten.add, aten.gt, aten.where, aten.sub, aten.div, aten.neg, aten.mul]
# Source node to ATen node mapping:
#   add_21 => add_21
#   add_23 => add_23
#   add_24 => add_24
#   denom => full_default, where
#   div_16 => div_16
#   div_17 => div_17
#   div_18 => div_18
#   div_19 => div_19
#   div_20 => div_20
#   div_21 => div_21
#   div_22 => div_22
#   div_23 => div_23
#   div_24 => div_24
#   full_default_2 => full_default_2
#   good => gt
#   lower => add_19
#   mul_16 => mul_16
#   mul_17 => mul_17
#   mul_18 => mul_18
#   mul_19 => mul_19
#   mul_20 => mul_20
#   mul_21 => mul_21
#   mul_26 => mul_26
#   mul_27 => mul_27
#   mul_28 => mul_28
#   mul_33 => mul_33
#   mul_34 => mul_34
#   neg_2 => neg_2
#   neg_4 => neg_4
#   neg_6 => neg_6
#   norm => add_20
#   select_4 => select_4
#   select_5 => select_5
#   select_6 => select_6
#   square_10 => pow_11
#   square_11 => pow_12
#   square_8 => pow_9
#   square_9 => pow_10
#   sub_19 => sub_19
#   sub_20 => sub_20
#   upper => add_18
#   where_3 => where_3
#   where_4 => where_4
# Graph fragment:
#   %getitem_66 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_66]
#   %getitem_67 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_67]
#   %getitem_68 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_68]
#   %getitem_69 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_69]
#   %tangents_1 : Tensor "f32[4, 128, 64, 3][24576, 192, 3, 1]cuda:0" = PlaceHolder[target=tangents_1]
#   %where_3 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=where_3]
#   %add_23 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=add_23]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_4 : Tensor "f32[4, 128, 64][24576, 192, 3]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%tangents_1, -1, 0), kwargs = {})
#   %select_5 : Tensor "f32[4, 128, 64][24576, 192, 3]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%tangents_1, -1, 1), kwargs = {})
#   %select_6 : Tensor "f32[4, 128, 64][24576, 192, 3]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%tangents_1, -1, 2), kwargs = {})
#   %pow_9 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_66, 2), kwargs = {})
#   %pow_10 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_67, 2), kwargs = {})
#   %add_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%pow_9, %pow_10), kwargs = {})
#   %pow_11 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_68, 2), kwargs = {})
#   %pow_12 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_69, 2), kwargs = {})
#   %add_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%pow_11, %pow_12), kwargs = {})
#   %add_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_18, %add_19), kwargs = {})
#   %gt : Tensor "b8[4, 128, 64][8192, 64, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.gt.Scalar](args = (%add_20, 1e-30), kwargs = {})
#   %where_3 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.where.self](args = (%gt, %select_6, %full_default_2), kwargs = {})
#   %full_default : Tensor "f32[][]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.full.default](args = ([], 1.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %where : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=9] = call_function[target=torch.ops.aten.where.self](args = (%gt, %add_20, %full_default), kwargs = {})
#   %sub_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%add_18, %add_19), kwargs = {})
#   %div_16 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sub_20, %where), kwargs = {})
#   %div_17 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_16, %where), kwargs = {})
#   %neg_2 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%where_3,), kwargs = {})
#   %mul_26 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_2, %div_17), kwargs = {})
#   %div_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.div.Tensor](args = (%where_3, %where), kwargs = {})
#   %mul_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_66, %getitem_69), kwargs = {})
#   %mul_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_67, %getitem_68), kwargs = {})
#   %sub_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_19, %mul_20), kwargs = {})
#   %mul_21 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%sub_19, 2), kwargs = {})
#   %div_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%mul_21, %where), kwargs = {})
#   %div_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_19, %where), kwargs = {})
#   %neg_4 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_5,), kwargs = {})
#   %mul_27 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_4, %div_20), kwargs = {})
#   %div_21 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_5, %where), kwargs = {})
#   %add_23 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_26, %mul_27), kwargs = {})
#   %mul_28 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.mul.Tensor](args = (%div_21, 2), kwargs = {})
#   %mul_16 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_66, %getitem_68), kwargs = {})
#   %mul_17 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_67, %getitem_69), kwargs = {})
#   %add_21 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_16, %mul_17), kwargs = {})
#   %mul_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_21, 2), kwargs = {})
#   %div_22 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%mul_18, %where), kwargs = {})
#   %div_23 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_22, %where), kwargs = {})
#   %neg_6 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_4,), kwargs = {})
#   %mul_33 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_6, %div_23), kwargs = {})
#   %div_24 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_4, %where), kwargs = {})
#   %add_24 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_23, %mul_33), kwargs = {})
#   %mul_34 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.mul.Tensor](args = (%div_24, 2), kwargs = {})
#   %where_4 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.where.self](args = (%gt, %add_24, %full_default_2), kwargs = {})
#   return %where_3,%div_18,%add_23,%mul_28,%mul_34,%where_4
triton_poi_fused_add_div_gt_mul_neg_pow_scalar_tensor_select_sub_where_2 = async_compile.triton('triton_poi_fused_add_div_gt_mul_neg_pow_scalar_tensor_select_sub_where_2', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/wg/cwgpfqnzpqgkykw5cygmdfxheusz6fokb7ahcbmscsdesdyzzseb.py
# Topologically Sorted Source Nodes: [neg_3, neg_5, mul_29, mul_30, mul_31, mul_32, mul_35, mul_36, add_25, add_26, mul_37, mul_38, add_27, add_28, add_29, add_30, pow_15, mul_39, mul_40, add_31, pow_16, mul_41, mul_42, add_32, pow_17, mul_43, mul_44, add_33, pow_18, mul_45, mul_46, add_34, unsqueeze_26, unsqueeze_27, unsqueeze_28, unsqueeze_29, cat_31], Original ATen: [aten.neg, aten.mul, aten.add, aten.pow, aten.stack]
# Source node to ATen node mapping:
#   add_25 => add_25
#   add_26 => add_26
#   add_27 => add_27
#   add_28 => add_28
#   add_29 => add_29
#   add_30 => add_30
#   add_31 => add_31
#   add_32 => add_32
#   add_33 => add_33
#   add_34 => add_34
#   cat_31 => cat_31
#   mul_29 => mul_29
#   mul_30 => mul_30
#   mul_31 => mul_31
#   mul_32 => mul_32
#   mul_35 => mul_35
#   mul_36 => mul_36
#   mul_37 => mul_37
#   mul_38 => mul_38
#   mul_39 => mul_39
#   mul_40 => mul_40
#   mul_41 => mul_41
#   mul_42 => mul_42
#   mul_43 => mul_43
#   mul_44 => mul_44
#   mul_45 => mul_45
#   mul_46 => mul_46
#   neg_3 => neg_3
#   neg_5 => neg_5
#   pow_15 => pow_15
#   pow_16 => pow_16
#   pow_17 => pow_17
#   pow_18 => pow_18
#   unsqueeze_26 => unsqueeze_26
#   unsqueeze_27 => unsqueeze_27
#   unsqueeze_28 => unsqueeze_28
#   unsqueeze_29 => unsqueeze_29
# Graph fragment:
#   %mul_28 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=mul_28]
#   %getitem_69 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_69]
#   %mul_34 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=mul_34]
#   %getitem_68 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_68]
#   %div_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=div_18]
#   %where_4 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0" = PlaceHolder[target=where_4]
#   %getitem_66 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_66]
#   %getitem_67 : Tensor "f32[4, 128, 64][32768, 256, 4]cuda:0" = PlaceHolder[target=getitem_67]
#   %neg_3 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%div_18,), kwargs = {})
#   %neg_5 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%mul_28,), kwargs = {})
#   %mul_29 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_5, %getitem_67), kwargs = {})
#   %mul_30 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_5, %getitem_68), kwargs = {})
#   %mul_31 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_28, %getitem_66), kwargs = {})
#   %mul_32 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_28, %getitem_69), kwargs = {})
#   %mul_35 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_34, %getitem_67), kwargs = {})
#   %mul_36 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_34, %getitem_69), kwargs = {})
#   %add_25 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_30, %mul_36), kwargs = {})
#   %add_26 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_31, %mul_35), kwargs = {})
#   %mul_37 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_34, %getitem_66), kwargs = {})
#   %mul_38 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%mul_34, %getitem_68), kwargs = {})
#   %add_27 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_32, %mul_38), kwargs = {})
#   %add_28 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_29, %mul_37), kwargs = {})
#   %add_29 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_18, %where_4), kwargs = {})
#   %add_30 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%neg_3, %where_4), kwargs = {})
#   %pow_15 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_69, 1.0), kwargs = {})
#   %mul_39 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_15, 2.0), kwargs = {})
#   %mul_40 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_30, %mul_39), kwargs = {})
#   %add_31 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_26, %mul_40), kwargs = {})
#   %pow_16 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_68, 1.0), kwargs = {})
#   %mul_41 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_16, 2.0), kwargs = {})
#   %mul_42 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_30, %mul_41), kwargs = {})
#   %add_32 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_28, %mul_42), kwargs = {})
#   %pow_17 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_67, 1.0), kwargs = {})
#   %mul_43 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_17, 2.0), kwargs = {})
#   %mul_44 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_29, %mul_43), kwargs = {})
#   %add_33 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_25, %mul_44), kwargs = {})
#   %pow_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_66, 1.0), kwargs = {})
#   %mul_45 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_18, 2.0), kwargs = {})
#   %mul_46 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_29, %mul_45), kwargs = {})
#   %add_34 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_27, %mul_46), kwargs = {})
#   %unsqueeze_26 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_34, 3), kwargs = {})
#   %unsqueeze_27 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_33, 3), kwargs = {})
#   %unsqueeze_28 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_32, 3), kwargs = {})
#   %unsqueeze_29 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_31, 3), kwargs = {})
#   %cat_31 : Tensor "f32[4, 128, 64, 4][32768, 256, 4, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_26, %unsqueeze_27, %unsqueeze_28, %unsqueeze_29], -1), kwargs = {})
#   return %cat_31
triton_poi_fused_add_mul_neg_pow_stack_3 = async_compile.triton('triton_poi_fused_add_mul_neg_pow_stack_3', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/tu/ctuidqagws2nntogf2j7hlohflnprvljaovbetn3l3wjlojmcbj2.py
# Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22, full_default_3, view_200, add_35, view_201, select_7, select_8, unsqueeze_30, expand_113, mul_47, sum_15, mul_49, sum_16, unsqueeze_31, expand_114, neg_7, mul_51, sum_17, mul_53, sum_18], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add, aten.select_backward, aten.view, aten.select, aten.unsqueeze, aten.neg]
# Source node to ATen node mapping:
#   add_22 => add_22
#   add_35 => add_35
#   clamp_min_8 => clamp_min_8
#   div_14 => div_14
#   div_15 => div_15
#   expand_112 => expand_112
#   expand_113 => expand_113
#   expand_114 => expand_114
#   full_default_2 => full_default_2
#   full_default_3 => full_default_3
#   gt_1 => gt_1
#   mul_23 => mul_23
#   mul_24 => mul_24
#   mul_25 => mul_25
#   mul_47 => mul_47
#   mul_49 => mul_49
#   mul_51 => mul_51
#   mul_53 => mul_53
#   neg_7 => neg_7
#   pow_14 => pow_14
#   select_7 => select_7
#   select_8 => select_8
#   sqrt_8 => sqrt_8
#   square_12 => pow_13
#   sum_13 => sum_13
#   sum_15 => sum_15
#   sum_16 => sum_16
#   sum_17 => sum_17
#   sum_18 => sum_18
#   unsqueeze_30 => unsqueeze_30
#   unsqueeze_31 => unsqueeze_31
#   view_200 => view_200
#   view_201 => view_201
#   where_2 => where_2
# Graph fragment:
#   %add_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0" = PlaceHolder[target=add_22]
#   %cat_31 : Tensor "f32[4, 128, 64, 4][32768, 256, 4, 1]cuda:0" = PlaceHolder[target=cat_31]
#   %getitem_63 : Tensor "f32[4, 8, 16, 64, 2, 2][65536, 8192, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=getitem_63]
#   %getitem_62 : Tensor "f32[4, 8, 16, 64, 2, 2][65536, 8192, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=getitem_62]
#   %pow_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 2), kwargs = {})
#   %sum_13 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_13, [-2, -1], True), kwargs = {})
#   %clamp_min_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_13, 1e-38), kwargs = {})
#   %sqrt_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_8,), kwargs = {})
#   %div_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%tangents_2, %sqrt_8), kwargs = {})
#   %mul_23 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_8, 2), kwargs = {})
#   %div_15 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_14, %mul_23), kwargs = {})
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %gt_1 : Tensor "b8[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_13, 1e-38), kwargs = {})
#   %where_2 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_1, %div_15, %full_default_2), kwargs = {})
#   %expand_112 : Tensor "f32[4, 64, 2, 2][64, 1, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_2, [4, 64, 2, 2]), kwargs = {})
#   %pow_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 1.0), kwargs = {})
#   %mul_24 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_14, 2.0), kwargs = {})
#   %mul_25 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_112, %mul_24), kwargs = {})
#   %add_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_14, %mul_25), kwargs = {})
#   %full_default_3 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.full.default](args = ([4, 128, 64, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_3, %add_22, 1, -1), kwargs = {})
#   %view_200 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_31, [4, 128, 64, 2, 2]), kwargs = {})
#   %add_35 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_scatter_default, %view_200), kwargs = {})
#   %view_201 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_35, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %select_7 : Tensor "f32[4, 8, 16, 64, 2][32768, 4096, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_201, -1, 0), kwargs = {})
#   %select_8 : Tensor "f32[4, 8, 16, 64, 2][32768, 4096, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_201, -1, 1), kwargs = {})
#   %unsqueeze_30 : Tensor "f32[4, 8, 16, 64, 2, 1][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_8, -1), kwargs = {})
#   %expand_113 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 0]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_30, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %mul_47 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_113, %getitem_63), kwargs = {})
#   %sum_15 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_47, [2, 4], True), kwargs = {})
#   %mul_49 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_113, %getitem_62), kwargs = {})
#   %sum_16 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_49, [2, 4], True), kwargs = {})
#   %unsqueeze_31 : Tensor "f32[4, 8, 16, 64, 2, 1][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_7, -1), kwargs = {})
#   %expand_114 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 0]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_31, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %neg_7 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%expand_114,), kwargs = {})
#   %mul_51 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_7, %getitem_63), kwargs = {})
#   %sum_17 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_51, [2, 4], True), kwargs = {})
#   %mul_53 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_114, %getitem_62), kwargs = {})
#   %sum_18 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_53, [2, 4], True), kwargs = {})
#   return %sum_15,%sum_17,%sum_16,%sum_18
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_sum_unsqueeze_view_where_4 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_sum_unsqueeze_view_where_4', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/cc/cccwvndoud3p5vgh6itclmmongq7hhn7uixox6xxwhcd54fyful3.py
# Topologically Sorted Source Nodes: [add_37, add_39, squeeze, squeeze_1, unsqueeze_32, unsqueeze_33, cat_32, squeeze_2, slice_45, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, div_26, neg_8, mul_55, div_27], Original ATen: [aten.add, aten.squeeze, aten.stack, aten.slice, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul]
# Source node to ATen node mapping:
#   add_37 => add_37
#   add_39 => add_39
#   cat_32 => cat_32
#   clamp_min_7 => clamp_min_7
#   div_26 => div_26
#   div_27 => div_27
#   mul_55 => mul_55
#   neg_8 => neg_8
#   slice_45 => slice_45
#   sqrt_7 => sqrt_7
#   square_7 => pow_8
#   squeeze => squeeze
#   squeeze_1 => squeeze_1
#   squeeze_2 => squeeze_2
#   sum_10 => sum_10
#   truediv_7 => div_7
#   unsqueeze_32 => unsqueeze_32
#   unsqueeze_33 => unsqueeze_33
# Graph fragment:
#   %sum_15 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_15]
#   %sum_18 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_18]
#   %sum_16 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_16]
#   %sum_17 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_17]
#   %cat_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_27]
#   %add_37 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_16, %sum_17), kwargs = {})
#   %add_39 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_15, %sum_18), kwargs = {})
#   %squeeze : Tensor "f32[4, 8, 1, 64, 2][1024, 128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_37, -2), kwargs = {})
#   %squeeze_1 : Tensor "f32[4, 8, 1, 64, 2][1024, 128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_39, -2), kwargs = {})
#   %unsqueeze_32 : Tensor "f32[4, 8, 1, 64, 2, 1][1024, 128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze_1, 5), kwargs = {})
#   %unsqueeze_33 : Tensor "f32[4, 8, 1, 64, 2, 1][1024, 128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze, 5), kwargs = {})
#   %cat_32 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_32, %unsqueeze_33], -1), kwargs = {})
#   %squeeze_2 : Tensor "f32[4, 8, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.squeeze.dim](args = (%cat_32, 2), kwargs = {})
#   %slice_45 : Tensor "f32[4, 7, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%squeeze_2, 1, 1, 8), kwargs = {})
#   %pow_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%cat_27, 2), kwargs = {})
#   %sum_10 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_8, [-2, -1], True), kwargs = {})
#   %clamp_min_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_10, 1e-38), kwargs = {})
#   %sqrt_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_7,), kwargs = {})
#   %div_7 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%cat_27, %sqrt_7), kwargs = {})
#   %div_26 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_7, %sqrt_7), kwargs = {})
#   %neg_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%slice_45,), kwargs = {})
#   %mul_55 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_8, %div_26), kwargs = {})
#   %div_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%slice_45, %sqrt_7), kwargs = {})
#   return %mul_55,%div_27
triton_poi_fused_add_clamp_min_div_mul_neg_pow_slice_sqrt_squeeze_stack_sum_5 = async_compile.triton('triton_poi_fused_add_clamp_min_div_mul_neg_pow_slice_sqrt_squeeze_stack_sum_5', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_mul_neg_pow_slice_sqrt_squeeze_stack_sum_5', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 9, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 200704}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_mul_neg_pow_slice_sqrt_squeeze_stack_sum_5(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 7168
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 2)
    x3 = xindex // 1792
    x4 = ((xindex // 2) % 896)
    x5 = xindex
    x7 = xindex // 4
    tmp22 = tl.load(in_ptr4 + (x5), xmask)
    tmp23 = tl.load(in_ptr4 + (4*x7), xmask, eviction_policy='evict_last')
    tmp25 = tl.load(in_ptr4 + (1 + 4*x7), xmask, eviction_policy='evict_last')
    tmp28 = tl.load(in_ptr4 + (2 + 4*x7), xmask, eviction_policy='evict_last')
    tmp31 = tl.load(in_ptr4 + (3 + 4*x7), xmask, eviction_policy='evict_last')
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (128 + x4 + 1024*x3), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (128 + x4 + 1024*x3), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 + tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 2, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (128 + x4 + 1024*x3), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp16 = tl.load(in_ptr3 + (128 + x4 + 1024*x3), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = -tmp20
    tmp24 = tmp23 * tmp23
    tmp26 = tmp25 * tmp25
    tmp27 = tmp24 + tmp26
    tmp29 = tmp28 * tmp28
    tmp30 = tmp27 + tmp29
    tmp32 = tmp31 * tmp31
    tmp33 = tmp30 + tmp32
    tmp34 = tl.full([1], 1e-38, tl.float32)
    tmp35 = tl.maximum(tmp33, tmp34, tl.PropagateNan.ALL)
    tmp36 = tl.sqrt_rn(tmp35)
    tmp37 = (tmp22 / tmp36)
    tmp38 = (tmp37 / tmp36)
    tmp39 = tmp21 * tmp38
    tmp40 = (tmp20 / tmp36)
    tl.store(out_ptr0 + (x5), tmp39, xmask)
    tl.store(out_ptr1 + (x5), tmp40, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/be/cbedp2h7k5qvjnj5topwrepj2pblvcjuiimqyaowj2ineef4gh4p.py
# Topologically Sorted Source Nodes: [full_default_2, square_7, sum_10, clamp_min_7, sqrt_7, sum_19, mul_56, div_28, gt_2, where_5, expand_115, pow_19, mul_57, mul_58], Original ATen: [aten.scalar_tensor, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.mul, aten.div, aten.gt, aten.where, aten.expand]
# Source node to ATen node mapping:
#   clamp_min_7 => clamp_min_7
#   div_28 => div_28
#   expand_115 => expand_115
#   full_default_2 => full_default_2
#   gt_2 => gt_2
#   mul_56 => mul_56
#   mul_57 => mul_57
#   mul_58 => mul_58
#   pow_19 => pow_19
#   sqrt_7 => sqrt_7
#   square_7 => pow_8
#   sum_10 => sum_10
#   sum_19 => sum_19
#   where_5 => where_5
# Graph fragment:
#   %cat_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_27]
#   %mul_55 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=mul_55]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %pow_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%cat_27, 2), kwargs = {})
#   %sum_10 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_8, [-2, -1], True), kwargs = {})
#   %clamp_min_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_10, 1e-38), kwargs = {})
#   %sqrt_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_7,), kwargs = {})
#   %sum_19 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_55, [3, 4], True), kwargs = {})
#   %mul_56 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_7, 2), kwargs = {})
#   %div_28 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_19, %mul_56), kwargs = {})
#   %gt_2 : Tensor "b8[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_10, 1e-38), kwargs = {})
#   %where_5 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_2, %div_28, %full_default_2), kwargs = {})
#   %expand_115 : Tensor "f32[4, 7, 64, 2, 2][448, 64, 1, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_5, [4, 7, 64, 2, 2]), kwargs = {})
#   %pow_19 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%cat_27, 1.0), kwargs = {})
#   %mul_57 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_19, 2.0), kwargs = {})
#   %mul_58 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_115, %mul_57), kwargs = {})
#   return %mul_58
triton_poi_fused_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_6 = async_compile.triton('triton_poi_fused_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_6', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_6', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 9, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 86016}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_6(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 7168
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (4*x1), xmask, eviction_policy='evict_last')
    tmp2 = tl.load(in_ptr0 + (1 + 4*x1), xmask, eviction_policy='evict_last')
    tmp5 = tl.load(in_ptr0 + (2 + 4*x1), xmask, eviction_policy='evict_last')
    tmp8 = tl.load(in_ptr0 + (3 + 4*x1), xmask, eviction_policy='evict_last')
    tmp13 = tl.load(in_ptr1 + (4*x1), xmask, eviction_policy='evict_last')
    tmp14 = tl.load(in_ptr1 + (1 + 4*x1), xmask, eviction_policy='evict_last')
    tmp16 = tl.load(in_ptr1 + (2 + 4*x1), xmask, eviction_policy='evict_last')
    tmp18 = tl.load(in_ptr1 + (3 + 4*x1), xmask, eviction_policy='evict_last')
    tmp27 = tl.load(in_ptr0 + (x2), xmask)
    tmp1 = tmp0 * tmp0
    tmp3 = tmp2 * tmp2
    tmp4 = tmp1 + tmp3
    tmp6 = tmp5 * tmp5
    tmp7 = tmp4 + tmp6
    tmp9 = tmp8 * tmp8
    tmp10 = tmp7 + tmp9
    tmp11 = tl.full([1], 1e-38, tl.float32)
    tmp12 = tmp10 > tmp11
    tmp15 = tmp13 + tmp14
    tmp17 = tmp15 + tmp16
    tmp19 = tmp17 + tmp18
    tmp20 = tl.maximum(tmp10, tmp11, tl.PropagateNan.ALL)
    tmp21 = tl.sqrt_rn(tmp20)
    tmp22 = tl.full([1], 2.0, tl.float32)
    tmp23 = tmp21 * tmp22
    tmp24 = (tmp19 / tmp23)
    tmp25 = tl.full([1], 0.0, tl.float32)
    tmp26 = tl.where(tmp12, tmp24, tmp25)
    tmp28 = tmp27 * tmp22
    tmp29 = tmp26 * tmp28
    tl.store(out_ptr0 + (x2), tmp29, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/un/cunkw6eoscfzpd2rfz32bywxrfe5mejtrm4t5qxh6ykmkfkos6ro.py
# Topologically Sorted Source Nodes: [add_40, select_9, select_10, unsqueeze_34, expand_116, mul_60, mul_62, unsqueeze_35, expand_117, neg_9, mul_64, add_41, mul_66, add_43, cat_35], Original ATen: [aten.add, aten.select, aten.unsqueeze, aten.expand, aten.mul, aten.neg, aten.stack]
# Source node to ATen node mapping:
#   add_40 => add_40
#   add_41 => add_41
#   add_43 => add_43
#   cat_35 => cat_35
#   expand_116 => expand_116
#   expand_117 => expand_117
#   mul_60 => mul_60
#   mul_62 => mul_62
#   mul_64 => mul_64
#   mul_66 => mul_66
#   neg_9 => neg_9
#   select_10 => select_10
#   select_9 => select_9
#   unsqueeze_34 => unsqueeze_34
#   unsqueeze_35 => unsqueeze_35
# Graph fragment:
#   %div_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=div_27]
#   %mul_58 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=mul_58]
#   %unsqueeze_15 : Tensor "f32[4, 1, 64, 1, 2][0, 256, 4, 4, 2]cuda:0" = PlaceHolder[target=unsqueeze_15]
#   %unsqueeze_14 : Tensor "f32[4, 1, 64, 1, 2][0, 256, 4, 4, 2]cuda:0" = PlaceHolder[target=unsqueeze_14]
#   %add_40 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_27, %mul_58), kwargs = {})
#   %select_9 : Tensor "f32[4, 7, 64, 2][1792, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%add_40, -1, 0), kwargs = {})
#   %select_10 : Tensor "f32[4, 7, 64, 2][1792, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%add_40, -1, 1), kwargs = {})
#   %unsqueeze_34 : Tensor "f32[4, 7, 64, 2, 1][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_10, -1), kwargs = {})
#   %expand_116 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 0]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_34, [4, 7, 64, 2, 2]), kwargs = {})
#   %mul_60 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_116, %unsqueeze_14), kwargs = {})
#   %mul_62 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_116, %unsqueeze_15), kwargs = {})
#   %unsqueeze_35 : Tensor "f32[4, 7, 64, 2, 1][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_9, -1), kwargs = {})
#   %expand_117 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 0]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_35, [4, 7, 64, 2, 2]), kwargs = {})
#   %neg_9 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%expand_117,), kwargs = {})
#   %mul_64 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_9, %unsqueeze_15), kwargs = {})
#   %add_41 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_60, %mul_64), kwargs = {})
#   %mul_66 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_117, %unsqueeze_14), kwargs = {})
#   %add_43 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_62, %mul_66), kwargs = {})
#   %cat_35 : Tensor "f32[4, 7, 64, 4, 2][3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_43, %add_41], 3), kwargs = {})
#   return %cat_35
triton_poi_fused_add_expand_mul_neg_select_stack_unsqueeze_7 = async_compile.triton('triton_poi_fused_add_expand_mul_neg_select_stack_unsqueeze_7', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_expand_mul_neg_select_stack_unsqueeze_7', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 12, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 114688}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_expand_mul_neg_select_stack_unsqueeze_7(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 14336
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x1 = ((xindex // 2) % 4)
    x4 = xindex // 8
    x0 = (xindex % 2)
    x2 = ((xindex // 8) % 64)
    x5 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (1 + 2*(x1) + 4*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (1 + 2*(x1) + 4*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 + tmp8
    tmp10 = tl.load(in_ptr2 + (2*x0 + 4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp11 = tmp9 * tmp10
    tmp12 = tl.load(in_ptr0 + (2*(x1) + 4*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp13 = tl.load(in_ptr1 + (2*(x1) + 4*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp14 = tmp12 + tmp13
    tmp15 = tl.load(in_ptr3 + (2*x0 + 4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tmp11 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp6, tmp17, tmp18)
    tmp20 = tmp0 >= tmp5
    tmp21 = tl.full([1], 4, tl.int64)
    tmp22 = tmp0 < tmp21
    tmp23 = tl.load(in_ptr0 + (1 + 2*((-2) + x1) + 4*x4), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp24 = tl.load(in_ptr1 + (1 + 2*((-2) + x1) + 4*x4), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp25 = tmp23 + tmp24
    tmp26 = tl.load(in_ptr3 + (2*x0 + 4*x2), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp27 = tmp25 * tmp26
    tmp28 = tl.load(in_ptr0 + (2*((-2) + x1) + 4*x4), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp29 = tl.load(in_ptr1 + (2*((-2) + x1) + 4*x4), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp30 = tmp28 + tmp29
    tmp31 = -tmp30
    tmp32 = tl.load(in_ptr2 + (2*x0 + 4*x2), tmp20 & xmask, eviction_policy='evict_last', other=0.0)
    tmp33 = tmp31 * tmp32
    tmp34 = tmp27 + tmp33
    tmp35 = tl.full(tmp34.shape, 0.0, tmp34.dtype)
    tmp36 = tl.where(tmp20, tmp34, tmp35)
    tmp37 = tl.where(tmp6, tmp19, tmp36)
    tl.store(out_ptr0 + (x5), tmp37, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/it/cit47k7hlckolc3rxrvvmh6jiwcauyaktrfzpqamjv3jpzoyptxg.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, e_6, div_30, neg_10, mul_67, div_31, sum_24, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow, aten.add]
# Source node to ATen node mapping:
#   add_46 => add_46
#   clamp_min_6 => clamp_min_6
#   div_30 => div_30
#   div_31 => div_31
#   div_32 => div_32
#   e_6 => div_6
#   expand_118 => expand_118
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_3 => gt_3
#   mul_67 => mul_67
#   mul_68 => mul_68
#   mul_69 => mul_69
#   mul_70 => mul_70
#   neg_10 => neg_10
#   pow_20 => pow_20
#   select_11 => select_11
#   slice_47 => slice_47
#   sqrt_6 => sqrt_6
#   stack_20 => view_195
#   sum_24 => sum_24
#   view_203 => view_203
#   view_204 => view_204
#   where_6 => where_6
# Graph fragment:
#   %cat_35 : Tensor "f32[4, 7, 64, 4, 2][3584, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_35]
#   %cat_24 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_24]
#   %sum_7 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_7]
#   %sum_24 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 768, 768, 768]cuda:0" = PlaceHolder[target=sum_24]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_11 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 0), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %select_11, 1, 0, 4), kwargs = {})
#   %slice_47 : Tensor "f32[4, 3, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_1, 1, 1, 4), kwargs = {})
#   %view_195 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_24, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_7, 1e-38), kwargs = {})
#   %sqrt_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_6,), kwargs = {})
#   %div_6 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_195, %sqrt_6), kwargs = {})
#   %div_30 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_6, %sqrt_6), kwargs = {})
#   %neg_10 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%slice_47,), kwargs = {})
#   %mul_67 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_10, %div_30), kwargs = {})
#   %div_31 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%slice_47, %sqrt_6), kwargs = {})
#   %sum_24 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_67, [3, 4, 5], True), kwargs = {})
#   %mul_68 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_6, 2), kwargs = {})
#   %div_32 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_24, %mul_68), kwargs = {})
#   %gt_3 : Tensor "b8[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_7, 1e-38), kwargs = {})
#   %where_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_3, %div_32, %full_default_2), kwargs = {})
#   %expand_118 : Tensor "f32[4, 3, 64, 2, 2, 2][192, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_6, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %pow_20 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_195, 1.0), kwargs = {})
#   %mul_69 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_20, 2.0), kwargs = {})
#   %mul_70 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_118, %mul_69), kwargs = {})
#   %add_46 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_31, %mul_70), kwargs = {})
#   return %sum_24,%add_46
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_8 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_8', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/xa/cxaef63t7vtk7lfjwa27vrwpjyzulsk2ipq3jvwbthv5l6viwcg7.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, neg_11], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.neg]
# Source node to ATen node mapping:
#   add_46 => add_46
#   clamp_min_6 => clamp_min_6
#   div_31 => div_31
#   div_32 => div_32
#   expand_118 => expand_118
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_3 => gt_3
#   mul_68 => mul_68
#   mul_69 => mul_69
#   mul_70 => mul_70
#   neg_11 => neg_11
#   pow_20 => pow_20
#   select_11 => select_11
#   select_13 => select_13
#   slice_47 => slice_47
#   sqrt_6 => sqrt_6
#   stack_20 => view_195
#   view_203 => view_203
#   view_204 => view_204
#   where_6 => where_6
# Graph fragment:
#   %add_46 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_46]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_11 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 0), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %select_11, 1, 0, 4), kwargs = {})
#   %slice_47 : Tensor "f32[4, 3, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_1, 1, 1, 4), kwargs = {})
#   %view_195 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_24, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_7, 1e-38), kwargs = {})
#   %sqrt_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_6,), kwargs = {})
#   %div_31 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%slice_47, %sqrt_6), kwargs = {})
#   %mul_68 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_6, 2), kwargs = {})
#   %div_32 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_24, %mul_68), kwargs = {})
#   %gt_3 : Tensor "b8[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_7, 1e-38), kwargs = {})
#   %where_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_3, %div_32, %full_default_2), kwargs = {})
#   %expand_118 : Tensor "f32[4, 3, 64, 2, 2, 2][192, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_6, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %pow_20 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_195, 1.0), kwargs = {})
#   %mul_69 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_20, 2.0), kwargs = {})
#   %mul_70 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_118, %mul_69), kwargs = {})
#   %add_46 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_31, %mul_70), kwargs = {})
#   %select_13 : Tensor "f32[4, 3, 64, 2, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_46, -3, 0), kwargs = {})
#   %neg_11 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_13,), kwargs = {})
#   return %neg_11
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_9 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_9', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_9', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 36864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_9(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 3072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), xmask)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/wd/cwdk56afe6na4klazhvzfeeo3mps5zk7xl7crcrmkeiyscsb6arw.py
# Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.add]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   cat_36 => cat_36
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   select_12 => select_12
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
# Graph fragment:
#   %cat_35 : Tensor "f32[4, 7, 64, 4, 2][3584, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_35]
#   %bmm_56 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_56]
#   %bmm_62 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_62]
#   %bmm_58 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_58]
#   %bmm_60 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_60]
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   return %add_51
triton_poi_fused_add_select_slice_backward_stack_view_10 = async_compile.triton('triton_poi_fused_add_select_slice_backward_stack_view_10', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_select_slice_backward_stack_view_10', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 147456}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_select_slice_backward_stack_view_10(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 4)
    x5 = xindex // 2048
    x6 = (xindex % 512)
    x8 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x9 = ((xindex // 8) % 256)
    x10 = xindex
    tmp0 = (1 + 2*x4).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1], 7, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (512 + x6 + 1024*x4 + 3584*x5), tmp3, other=0.0)
    tmp5 = tl.full([1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = (x4).to(tl.int64)
    tmp8 = (tmp7).to(tl.int64)
    tmp9 = tl.full([1], 3, tl.int64)
    tmp10 = tmp8 < tmp9
    tmp11 = (x8).to(tl.int32)
    tmp12 = tl.full([1], 0, tl.int64)
    tmp13 = tmp11 >= tmp12
    tmp14 = (x8).to(tl.int64)
    tmp15 = (tmp14).to(tl.int64)
    tmp16 = tl.full([1], 2, tl.int64)
    tmp17 = tmp15 < tmp16
    tmp18 = tmp17 & tmp10
    tmp19 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x9 + 768*x5), tmp18, other=0.0)
    tmp20 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x9 + 768*x5), tmp18, other=0.0)
    tmp21 = tmp19 + tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp18, tmp21, tmp22)
    tmp24 = tmp11 >= tmp16
    tmp25 = tl.full([1], 4, tl.int64)
    tmp26 = tmp11 < tmp25
    tmp27 = tmp24 & tmp10
    tmp28 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x9 + 768*x5), tmp27, other=0.0)
    tmp29 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x9 + 768*x5), tmp27, other=0.0)
    tmp30 = tmp28 + tmp29
    tmp31 = tl.full(tmp30.shape, 0.0, tmp30.dtype)
    tmp32 = tl.where(tmp27, tmp30, tmp31)
    tmp33 = tl.where(tmp17, tmp23, tmp32)
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp10, tmp33, tmp34)
    tmp36 = tl.where(tmp10, tmp35, tmp5)
    tmp37 = tmp6 + tmp36
    tl.store(out_ptr0 + (x10), tmp37, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/a4/ca4kyjytesz5enpiwjcrwopdfju7vi5u4xlgjgzoogh2lr7x5qqa.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, e_5, div_34, neg_12, mul_71, div_35, sum_25, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_53 => add_53
#   cat_36 => cat_36
#   clamp_min_5 => clamp_min_5
#   div_34 => div_34
#   div_35 => div_35
#   div_36 => div_36
#   e_5 => div_5
#   expand_119 => expand_119
#   full_default_13 => full_default_13
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_4 => gt_4
#   mul_71 => mul_71
#   mul_72 => mul_72
#   mul_73 => mul_73
#   mul_74 => mul_74
#   neg_12 => neg_12
#   pow_21 => pow_21
#   select_12 => select_12
#   select_15 => select_15
#   slice_49 => slice_49
#   sqrt_5 => sqrt_5
#   stack_18 => view_180
#   sum_25 => sum_25
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   where_7 => where_7
# Graph fragment:
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_51]
#   %cat_21 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_21]
#   %sum_6 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_6]
#   %sum_25 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 256, 1, 256, 256, 256]cuda:0" = PlaceHolder[target=sum_25]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_15 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 0), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_5 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %select_15, 1, 0, 2), kwargs = {})
#   %slice_49 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_5, 1, 1, 2), kwargs = {})
#   %view_180 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_21, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_6, 1e-38), kwargs = {})
#   %sqrt_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_5,), kwargs = {})
#   %div_5 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_180, %sqrt_5), kwargs = {})
#   %div_34 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_5, %sqrt_5), kwargs = {})
#   %neg_12 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%slice_49,), kwargs = {})
#   %mul_71 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_12, %div_34), kwargs = {})
#   %div_35 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%slice_49, %sqrt_5), kwargs = {})
#   %sum_25 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_71, [3, 4, 5], True), kwargs = {})
#   %mul_72 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_5, 2), kwargs = {})
#   %div_36 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_25, %mul_72), kwargs = {})
#   %gt_4 : Tensor "b8[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_6, 1e-38), kwargs = {})
#   %where_7 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_4, %div_36, %full_default_2), kwargs = {})
#   %expand_119 : Tensor "f32[4, 1, 64, 2, 2, 2][64, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_7, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %pow_21 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_180, 1.0), kwargs = {})
#   %mul_73 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_21, 2.0), kwargs = {})
#   %mul_74 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_119, %mul_73), kwargs = {})
#   %add_53 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_35, %mul_74), kwargs = {})
#   return %sum_25,%add_53
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_11 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_11', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 256, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_11', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 3, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 1024, 'r0_': 32768}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_11(in_out_ptr0, in_ptr0, in_ptr1, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 256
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
    r0_2 = r0_index
    x0 = (xindex % 64)
    x1 = xindex // 64
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (1024 + r0_2 + 8*x0 + 2048*x1), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp2 = tl.load(in_out_ptr0 + (r0_2 + 8*x3), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp3 = tl.load(in_ptr1 + (x3), xmask, eviction_policy='evict_last')
    tmp1 = -tmp0
    tmp4 = tl.full([1, 1], 1e-38, tl.float32)
    tmp5 = tl.maximum(tmp3, tmp4, tl.PropagateNan.ALL)
    tmp6 = tl.sqrt_rn(tmp5)
    tmp7 = (tmp2 / tmp6)
    tmp8 = (tmp7 / tmp6)
    tmp9 = tmp1 * tmp8
    tmp10 = tl.broadcast_to(tmp9, [XBLOCK, R0_BLOCK])
    tmp12 = tl.where(r0_mask & xmask, tmp10, 0)
    tmp13 = tl.sum(tmp12, 1)[:, None].to(tl.float32)
    tmp14 = (tmp0 / tmp6)
    tmp15 = tmp3 > tmp4
    tmp16 = tl.full([1, 1], 2.0, tl.float32)
    tmp17 = tmp6 * tmp16
    tmp18 = (tmp13 / tmp17)
    tmp19 = tl.full([1, 1], 0.0, tl.float32)
    tmp20 = tl.where(tmp15, tmp18, tmp19)
    tmp21 = tmp2 * tmp16
    tmp22 = tmp20 * tmp21
    tmp23 = tmp14 + tmp22
    tl.store(in_out_ptr0 + (r0_2 + 8*x3), tmp23, r0_mask & xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/c5/cc5rsuyqjy36vnfmph7xkqzkeae5mpjyxnphkuybjfvut6qeoijt.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, neg_13], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_53 => add_53
#   cat_36 => cat_36
#   clamp_min_5 => clamp_min_5
#   div_35 => div_35
#   div_36 => div_36
#   expand_119 => expand_119
#   full_default_13 => full_default_13
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_4 => gt_4
#   mul_72 => mul_72
#   mul_73 => mul_73
#   mul_74 => mul_74
#   neg_13 => neg_13
#   pow_21 => pow_21
#   select_12 => select_12
#   select_15 => select_15
#   select_17 => select_17
#   slice_49 => slice_49
#   sqrt_5 => sqrt_5
#   stack_18 => view_180
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   where_7 => where_7
# Graph fragment:
#   %add_53 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_53]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_15 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 0), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_5 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %select_15, 1, 0, 2), kwargs = {})
#   %slice_49 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_5, 1, 1, 2), kwargs = {})
#   %view_180 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_21, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_6, 1e-38), kwargs = {})
#   %sqrt_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_5,), kwargs = {})
#   %div_35 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%slice_49, %sqrt_5), kwargs = {})
#   %mul_72 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_5, 2), kwargs = {})
#   %div_36 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_25, %mul_72), kwargs = {})
#   %gt_4 : Tensor "b8[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_6, 1e-38), kwargs = {})
#   %where_7 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_4, %div_36, %full_default_2), kwargs = {})
#   %expand_119 : Tensor "f32[4, 1, 64, 2, 2, 2][64, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_7, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %pow_21 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_180, 1.0), kwargs = {})
#   %mul_73 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_21, 2.0), kwargs = {})
#   %mul_74 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_119, %mul_73), kwargs = {})
#   %add_53 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_35, %mul_74), kwargs = {})
#   %select_17 : Tensor "f32[4, 1, 64, 2, 2][512, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_53, -3, 0), kwargs = {})
#   %neg_13 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_17,), kwargs = {})
#   return %neg_13
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 12288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), xmask)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/5l/c5llgbubxdp3qcwx3wtv6igphsscd2mhb5pn3kamvsipst34href.py
# Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.add]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_54 => add_54
#   add_56 => add_56
#   add_58 => add_58
#   cat_36 => cat_36
#   cat_38 => cat_38
#   full_default_13 => full_default_13
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   select_12 => select_12
#   select_16 => select_16
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   view_221 => view_221
#   view_224 => view_224
#   view_227 => view_227
#   view_230 => view_230
#   view_232 => view_232
# Graph fragment:
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_51]
#   %bmm_64 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_64]
#   %bmm_70 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_70]
#   %bmm_66 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_66]
#   %bmm_68 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_68]
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_16 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 1), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_221 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_64, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_224 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_66, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_227 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_68, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_54 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_224, %view_227), kwargs = {})
#   %view_230 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_70, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_56 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_221, %view_230), kwargs = {})
#   %cat_38 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_56, %add_54], 3), kwargs = {})
#   %view_232 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_38, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_7 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_232, 1, 0, 1), kwargs = {})
#   %add_58 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_16, %slice_scatter_default_7), kwargs = {})
#   return %add_58
triton_poi_fused_add_select_slice_backward_stack_view_13 = async_compile.triton('triton_poi_fused_add_select_slice_backward_stack_view_13', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_select_slice_backward_stack_view_13', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 65536}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_select_slice_backward_stack_view_13(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/y4/cy4szczlj6k7asptpvny3ec7hwoikif6mi24znaja6in7e34m4t2.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, neg_16, mul_79, clamp_min_3, sqrt_3, div_43, sum_27, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.neg, aten.mul, aten.clamp_min, aten.sqrt, aten.div, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_54 => add_54
#   add_56 => add_56
#   add_58 => add_58
#   add_61 => add_61
#   add_63 => add_63
#   add_65 => add_65
#   add_67 => add_67
#   cat_36 => cat_36
#   cat_38 => cat_38
#   cat_40 => cat_40
#   clamp_min_3 => clamp_min_3
#   div_43 => div_43
#   div_44 => div_44
#   expand_121 => expand_121
#   full_default_13 => full_default_13
#   full_default_18 => full_default_18
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_6 => gt_6
#   mul_79 => mul_79
#   mul_80 => mul_80
#   mul_81 => mul_81
#   mul_82 => mul_82
#   neg_16 => neg_16
#   pow_23 => pow_23
#   select_12 => select_12
#   select_16 => select_16
#   select_20 => select_20
#   sqrt_3 => sqrt_3
#   stack_15 => view_152
#   sum_27 => sum_27
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   view_221 => view_221
#   view_224 => view_224
#   view_227 => view_227
#   view_230 => view_230
#   view_232 => view_232
#   view_234 => view_234
#   view_236 => view_236
#   view_239 => view_239
#   view_242 => view_242
#   view_245 => view_245
#   view_247 => view_247
#   where_9 => where_9
# Graph fragment:
#   %add_58 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_58]
#   %div_42 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=div_42]
#   %sum_4 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_4]
#   %sum_27 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 256, 1, 256, 256, 256]cuda:0" = PlaceHolder[target=sum_27]
#   %cat_18 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_18]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_16 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 1), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_221 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_64, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_224 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_66, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_227 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_68, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_54 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_224, %view_227), kwargs = {})
#   %view_230 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_70, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_56 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_221, %view_230), kwargs = {})
#   %cat_38 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_56, %add_54], 3), kwargs = {})
#   %view_232 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_38, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_7 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_232, 1, 0, 1), kwargs = {})
#   %add_58 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_16, %slice_scatter_default_7), kwargs = {})
#   %view_234 : Tensor "f32[4, 1, 2, 64, 2, 2, 2][1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_58, [4, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_20 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_234, 2, 1), kwargs = {})
#   %full_default_18 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 1, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_236 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_72, [4, 0, 64, 2, 2]), kwargs = {})
#   %view_239 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_74, [4, 0, 64, 2, 2]), kwargs = {})
#   %view_242 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_76, [4, 0, 64, 2, 2]), kwargs = {})
#   %add_61 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_239, %view_242), kwargs = {})
#   %view_245 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_78, [4, 0, 64, 2, 2]), kwargs = {})
#   %add_63 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_236, %view_245), kwargs = {})
#   %cat_40 : Tensor "f32[4, 0, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_63, %add_61], 3), kwargs = {})
#   %view_247 : Tensor "f32[4, 0, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_40, [4, 0, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_11 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_18, %view_247, 1, 0, 0), kwargs = {})
#   %add_65 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_20, %slice_scatter_default_11), kwargs = {})
#   %neg_16 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%add_65,), kwargs = {})
#   %mul_79 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_16, %div_42), kwargs = {})
#   %clamp_min_3 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_4, 1e-38), kwargs = {})
#   %sqrt_3 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_3,), kwargs = {})
#   %div_43 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_65, %sqrt_3), kwargs = {})
#   %sum_27 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_79, [3, 4, 5], True), kwargs = {})
#   %mul_80 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_3, 2), kwargs = {})
#   %div_44 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_27, %mul_80), kwargs = {})
#   %gt_6 : Tensor "b8[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_4, 1e-38), kwargs = {})
#   %where_9 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_6, %div_44, %full_default_2), kwargs = {})
#   %expand_121 : Tensor "f32[4, 1, 64, 2, 2, 2][64, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_9, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %view_152 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_18, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %pow_23 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_152, 1.0), kwargs = {})
#   %mul_81 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_23, 2.0), kwargs = {})
#   %mul_82 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_121, %mul_81), kwargs = {})
#   %add_67 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_43, %mul_82), kwargs = {})
#   return %sum_27,%add_67
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_14 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_14', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 256, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_14', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 1024, 'r0_': 40960}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_14(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 256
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
    r0_2 = r0_index
    x0 = (xindex % 64)
    x1 = xindex // 64
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + r0_2 + 8*x0 + 1024*x1), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp10 = tl.load(in_ptr1 + (r0_2 + 8*x3), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr2 + (x3), xmask, eviction_policy='evict_last')
    tmp26 = tl.load(in_out_ptr0 + (r0_2 + 8*x3), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp1 < tmp1
    tmp3 = tl.full([1, 1], float("nan"), tl.float32)
    tmp4 = tl.full(tmp3.shape, 0.0, tmp3.dtype)
    tmp5 = tl.where(tmp2, tmp3, tmp4)
    tmp6 = tl.full([1, 1], 0.0, tl.float32)
    tmp7 = tl.where(tmp2, tmp5, tmp6)
    tmp8 = tmp0 + tmp7
    tmp9 = -tmp8
    tmp11 = tmp9 * tmp10
    tmp12 = tl.broadcast_to(tmp11, [XBLOCK, R0_BLOCK])
    tmp14 = tl.where(r0_mask & xmask, tmp12, 0)
    tmp15 = tl.sum(tmp14, 1)[:, None].to(tl.float32)
    tmp17 = tl.full([1, 1], 1e-38, tl.float32)
    tmp18 = tl.maximum(tmp16, tmp17, tl.PropagateNan.ALL)
    tmp19 = tl.sqrt_rn(tmp18)
    tmp20 = (tmp8 / tmp19)
    tmp21 = tmp16 > tmp17
    tmp22 = tl.full([1, 1], 2.0, tl.float32)
    tmp23 = tmp19 * tmp22
    tmp24 = (tmp15 / tmp23)
    tmp25 = tl.where(tmp21, tmp24, tmp6)
    tmp27 = tmp26 * tmp22
    tmp28 = tmp25 * tmp27
    tmp29 = tmp20 + tmp28
    tl.store(in_out_ptr0 + (r0_2 + 8*x3), tmp29, r0_mask & xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/hs/chsmk6dxqskhhqcnrrgzrs7etl7pyjeei6yvt7b7wrxmzepjpfbw.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_19, full_default_18, view_237, view_240, view_243, add_62, view_246, add_64, cat_41, view_248, add_66, view_250, view_251, view_253, view_254, view_256, add_68, view_257, add_69, view_259, add_70, view_260, add_71, cat_42, view_261, cat_43, view_262, add_72, add_73, neg_18, mul_83, clamp_min_2, sqrt_2, div_47, sum_28, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.neg, aten.mul, aten.clamp_min, aten.sqrt, aten.div, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_54 => add_54
#   add_56 => add_56
#   add_58 => add_58
#   add_62 => add_62
#   add_64 => add_64
#   add_66 => add_66
#   add_68 => add_68
#   add_69 => add_69
#   add_70 => add_70
#   add_71 => add_71
#   add_72 => add_72
#   add_73 => add_73
#   add_74 => add_74
#   cat_36 => cat_36
#   cat_38 => cat_38
#   cat_41 => cat_41
#   cat_42 => cat_42
#   cat_43 => cat_43
#   clamp_min_2 => clamp_min_2
#   div_47 => div_47
#   div_48 => div_48
#   expand_122 => expand_122
#   full_default_13 => full_default_13
#   full_default_18 => full_default_18
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_7 => gt_7
#   mul_83 => mul_83
#   mul_84 => mul_84
#   mul_85 => mul_85
#   mul_86 => mul_86
#   neg_18 => neg_18
#   pow_24 => pow_24
#   select_12 => select_12
#   select_16 => select_16
#   select_19 => select_19
#   sqrt_2 => sqrt_2
#   stack_14 => view_139
#   sum_28 => sum_28
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   view_221 => view_221
#   view_224 => view_224
#   view_227 => view_227
#   view_230 => view_230
#   view_232 => view_232
#   view_234 => view_234
#   view_237 => view_237
#   view_240 => view_240
#   view_243 => view_243
#   view_246 => view_246
#   view_248 => view_248
#   view_250 => view_250
#   view_251 => view_251
#   view_253 => view_253
#   view_254 => view_254
#   view_256 => view_256
#   view_257 => view_257
#   view_259 => view_259
#   view_260 => view_260
#   view_261 => view_261
#   view_262 => view_262
#   where_10 => where_10
# Graph fragment:
#   %add_58 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_58]
#   %bmm_80 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_80]
#   %bmm_86 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_86]
#   %bmm_82 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_82]
#   %bmm_84 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_84]
#   %add_72 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_72]
#   %bmm_83 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_83]
#   %bmm_87 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_87]
#   %bmm_81 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_81]
#   %bmm_85 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_85]
#   %add_73 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_73]
#   %div_46 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=div_46]
#   %sum_3 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_3]
#   %sum_28 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 512, 512, 512]cuda:0" = PlaceHolder[target=sum_28]
#   %cat_17 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_17]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_16 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 1), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_221 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_64, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_224 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_66, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_227 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_68, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_54 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_224, %view_227), kwargs = {})
#   %view_230 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_70, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_56 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_221, %view_230), kwargs = {})
#   %cat_38 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_56, %add_54], 3), kwargs = {})
#   %view_232 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_38, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_7 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_232, 1, 0, 1), kwargs = {})
#   %add_58 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_16, %slice_scatter_default_7), kwargs = {})
#   %view_234 : Tensor "f32[4, 1, 2, 64, 2, 2, 2][1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_58, [4, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_19 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_234, 2, 0), kwargs = {})
#   %full_default_18 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 1, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_9 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_18, %select_19, 1, 0, 1), kwargs = {})
#   %slice_scatter_default_10 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %slice_scatter_default_9, 1, 0, 1), kwargs = {})
#   %view_237 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_73, [4, 0, 64, 2, 2]), kwargs = {})
#   %view_240 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_75, [4, 0, 64, 2, 2]), kwargs = {})
#   %view_243 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_77, [4, 0, 64, 2, 2]), kwargs = {})
#   %add_62 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_237, %view_243), kwargs = {})
#   %view_246 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_79, [4, 0, 64, 2, 2]), kwargs = {})
#   %add_64 : Tensor "f32[4, 0, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_240, %view_246), kwargs = {})
#   %cat_41 : Tensor "f32[4, 0, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_64, %add_62], 3), kwargs = {})
#   %view_248 : Tensor "f32[4, 0, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_41, [4, 0, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_12 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_248, 1, 2, 9223372036854775807, 2), kwargs = {})
#   %add_66 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_10, %slice_scatter_default_12), kwargs = {})
#   %view_250 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_80, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_251 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_81, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_253 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_82, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_254 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_83, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_256 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_84, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_68 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_253, %view_256), kwargs = {})
#   %view_257 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_85, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_69 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_251, %view_257), kwargs = {})
#   %view_259 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_86, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_70 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_250, %view_259), kwargs = {})
#   %view_260 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_87, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_71 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_254, %view_260), kwargs = {})
#   %cat_42 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_70, %add_68], 3), kwargs = {})
#   %view_261 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_42, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %cat_43 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_71, %add_69], 3), kwargs = {})
#   %view_262 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_43, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_261, 1, 0, 1, 2), kwargs = {})
#   %add_72 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_66, %slice_scatter_default_13), kwargs = {})
#   %slice_scatter_default_14 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %view_262, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %add_73 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_72, %slice_scatter_default_14), kwargs = {})
#   %neg_18 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%add_73,), kwargs = {})
#   %mul_83 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_18, %div_46), kwargs = {})
#   %clamp_min_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_3, 1e-38), kwargs = {})
#   %sqrt_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_2,), kwargs = {})
#   %div_47 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_73, %sqrt_2), kwargs = {})
#   %sum_28 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_83, [3, 4, 5], True), kwargs = {})
#   %mul_84 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_2, 2), kwargs = {})
#   %div_48 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_28, %mul_84), kwargs = {})
#   %gt_7 : Tensor "b8[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_3, 1e-38), kwargs = {})
#   %where_10 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_7, %div_48, %full_default_2), kwargs = {})
#   %expand_122 : Tensor "f32[4, 2, 64, 2, 2, 2][128, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_10, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_139 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_17, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %pow_24 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_139, 1.0), kwargs = {})
#   %mul_85 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_24, 2.0), kwargs = {})
#   %mul_86 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_122, %mul_85), kwargs = {})
#   %add_74 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_47, %mul_86), kwargs = {})
#   return %add_72,%add_73,%sum_28,%add_74
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 512, 'r0_': 8},
    reduction_hint=ReductionHint.INNER,
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 12, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 2048, 'r0_': 106496}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 512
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
    x1 = ((xindex // 64) % 2)
    r0_7 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 128
    r0_8 = r0_index // 2
    r0_3 = (r0_index % 2)
    r0_4 = ((r0_index // 2) % 2)
    r0_5 = r0_index // 4
    x6 = xindex
    tmp78 = tl.load(in_ptr9 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp84 = tl.load(in_ptr10 + (x6), xmask, eviction_policy='evict_last')
    tmp94 = tl.load(in_ptr11 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp0 = (x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (r0_7 + 8*x0 + 1024*x2), r0_mask & tmp3 & xmask, eviction_policy='evict_last', other=0.0)
    tmp5 = tl.full([1, 1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1, 1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = tl.full([1, 1], 0, tl.int64)
    tmp10 = tmp1 == tmp9
    tmp11 = tmp8 & tmp10
    tmp12 = tl.full([1, 1], float("nan"), tl.float32)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp11, tmp12, tmp13)
    tmp15 = tl.where(tmp11, tmp14, tmp5)
    tmp16 = tmp6 + tmp15
    tmp17 = tmp3 & tmp10
    tmp18 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp19 = tl.full([1, 1], 0, tl.int64)
    tmp20 = tmp18 >= tmp19
    tmp21 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp22 = (tmp21).to(tl.int64)
    tmp23 = tl.full([1, 1], 2, tl.int64)
    tmp24 = tmp22 < tmp23
    tmp25 = tmp24 & tmp17
    tmp26 = tl.load(in_ptr1 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp25 & xmask, eviction_policy='evict_last', other=0.0)
    tmp27 = tl.load(in_ptr2 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp25 & xmask, eviction_policy='evict_last', other=0.0)
    tmp28 = tmp26 + tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp25, tmp28, tmp29)
    tmp31 = tmp18 >= tmp23
    tmp32 = tl.full([1, 1], 4, tl.int64)
    tmp33 = tmp18 < tmp32
    tmp34 = tmp31 & tmp17
    tmp35 = tl.load(in_ptr3 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp34 & xmask, eviction_policy='evict_last', other=0.0)
    tmp36 = tl.load(in_ptr4 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp34 & xmask, eviction_policy='evict_last', other=0.0)
    tmp37 = tmp35 + tmp36
    tmp38 = tl.full(tmp37.shape, 0.0, tmp37.dtype)
    tmp39 = tl.where(tmp34, tmp37, tmp38)
    tmp40 = tl.where(tmp24, tmp30, tmp39)
    tmp41 = tl.full(tmp40.shape, 0.0, tmp40.dtype)
    tmp42 = tl.where(tmp17, tmp40, tmp41)
    tmp43 = tl.where(tmp17, tmp42, tmp5)
    tmp44 = tmp16 + tmp43
    tmp45 = tmp1 >= tmp2
    tmp46 = ((((-1) + x1) % 2)).to(tl.int64)
    tmp47 = (tmp46).to(tl.int64)
    tmp48 = tmp47 == tmp9
    tmp49 = tmp45 & tmp48
    tmp50 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp51 = tl.full([1, 1], 0, tl.int64)
    tmp52 = tmp50 >= tmp51
    tmp53 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp54 = (tmp53).to(tl.int64)
    tmp55 = tl.full([1, 1], 2, tl.int64)
    tmp56 = tmp54 < tmp55
    tmp57 = tmp56 & tmp49
    tmp58 = tl.load(in_ptr5 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp57 & xmask, eviction_policy='evict_last', other=0.0)
    tmp59 = tl.load(in_ptr6 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp57 & xmask, eviction_policy='evict_last', other=0.0)
    tmp60 = tmp58 + tmp59
    tmp61 = tl.full(tmp60.shape, 0.0, tmp60.dtype)
    tmp62 = tl.where(tmp57, tmp60, tmp61)
    tmp63 = tmp50 >= tmp55
    tmp64 = tl.full([1, 1], 4, tl.int64)
    tmp65 = tmp50 < tmp64
    tmp66 = tmp63 & tmp49
    tmp67 = tl.load(in_ptr7 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp66 & xmask, eviction_policy='evict_last', other=0.0)
    tmp68 = tl.load(in_ptr8 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp66 & xmask, eviction_policy='evict_last', other=0.0)
    tmp69 = tmp67 + tmp68
    tmp70 = tl.full(tmp69.shape, 0.0, tmp69.dtype)
    tmp71 = tl.where(tmp66, tmp69, tmp70)
    tmp72 = tl.where(tmp56, tmp62, tmp71)
    tmp73 = tl.full(tmp72.shape, 0.0, tmp72.dtype)
    tmp74 = tl.where(tmp49, tmp72, tmp73)
    tmp75 = tl.where(tmp49, tmp74, tmp5)
    tmp76 = tmp44 + tmp75
    tmp77 = -tmp76
    tmp79 = tmp77 * tmp78
    tmp80 = tl.broadcast_to(tmp79, [XBLOCK, R0_BLOCK])
    tmp82 = tl.where(r0_mask & xmask, tmp80, 0)
    tmp83 = tl.sum(tmp82, 1)[:, None].to(tl.float32)
    tmp85 = tl.full([1, 1], 1e-38, tl.float32)
    tmp86 = tl.maximum(tmp84, tmp85, tl.PropagateNan.ALL)
    tmp87 = tl.sqrt_rn(tmp86)
    tmp88 = (tmp76 / tmp87)
    tmp89 = tmp84 > tmp85
    tmp90 = tl.full([1, 1], 2.0, tl.float32)
    tmp91 = tmp87 * tmp90
    tmp92 = (tmp83 / tmp91)
    tmp93 = tl.where(tmp89, tmp92, tmp5)
    tmp95 = tmp94 * tmp90
    tmp96 = tmp93 * tmp95
    tmp97 = tmp88 + tmp96
    tl.store(in_out_ptr0 + (r0_7 + 8*x6), tmp97, r0_mask & xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/e7/ce75qqm3vp2dt5dcvf6bepc4b42gg2f72wm74kxnpkrxdv3uo56e.py
# Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, neg_19], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.neg]
# Source node to ATen node mapping:
#   add_74 => add_74
#   clamp_min_2 => clamp_min_2
#   div_47 => div_47
#   div_48 => div_48
#   expand_122 => expand_122
#   full_default_2 => full_default_2
#   gt_7 => gt_7
#   mul_84 => mul_84
#   mul_85 => mul_85
#   mul_86 => mul_86
#   neg_19 => neg_19
#   pow_24 => pow_24
#   select_25 => select_25
#   sqrt_2 => sqrt_2
#   stack_14 => view_139
#   where_10 => where_10
# Graph fragment:
#   %add_74 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_74]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %clamp_min_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_3, 1e-38), kwargs = {})
#   %sqrt_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_2,), kwargs = {})
#   %div_47 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_73, %sqrt_2), kwargs = {})
#   %mul_84 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_2, 2), kwargs = {})
#   %div_48 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_28, %mul_84), kwargs = {})
#   %gt_7 : Tensor "b8[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_3, 1e-38), kwargs = {})
#   %where_10 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_7, %div_48, %full_default_2), kwargs = {})
#   %expand_122 : Tensor "f32[4, 2, 64, 2, 2, 2][128, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_10, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_139 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_17, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %pow_24 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_139, 1.0), kwargs = {})
#   %mul_85 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_24, 2.0), kwargs = {})
#   %mul_86 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_122, %mul_85), kwargs = {})
#   %add_74 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_47, %mul_86), kwargs = {})
#   %select_25 : Tensor "f32[4, 2, 64, 2, 2][1024, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_74, -3, 0), kwargs = {})
#   %neg_19 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_25,), kwargs = {})
#   return %neg_19
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_16 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_16', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 2048}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_16', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 24576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_16(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 2048
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), xmask)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ew/cewdy2bfbvm55kq6w5bemzwfldntaw6ndjjo2krhqypiuaqqphzi.py
# Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_48, view_222, view_225, view_228, add_55, view_231, add_57, cat_39, view_233, add_59, view_264, view_265, view_267, view_268, view_270, add_75, view_271, add_76, view_273, add_77, view_274, add_78, cat_44, view_275, cat_45, view_276, add_79, add_80, stack_13, clamp_min_1, sqrt_1, item_4, div_50, neg_20, mul_87, div_51, sum_29, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
# Source node to ATen node mapping:
#   add_47 => add_47
#   add_49 => add_49
#   add_51 => add_51
#   add_55 => add_55
#   add_57 => add_57
#   add_59 => add_59
#   add_75 => add_75
#   add_76 => add_76
#   add_77 => add_77
#   add_78 => add_78
#   add_79 => add_79
#   add_80 => add_80
#   add_81 => add_81
#   cat_36 => cat_36
#   cat_39 => cat_39
#   cat_44 => cat_44
#   cat_45 => cat_45
#   clamp_min_1 => clamp_min_1
#   div_50 => div_50
#   div_51 => div_51
#   div_52 => div_52
#   expand_123 => expand_123
#   full_default_13 => full_default_13
#   full_default_2 => full_default_2
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   gt_8 => gt_8
#   item_4 => div_1
#   mul_87 => mul_87
#   mul_88 => mul_88
#   mul_89 => mul_89
#   mul_90 => mul_90
#   neg_20 => neg_20
#   pow_25 => pow_25
#   select_12 => select_12
#   select_15 => select_15
#   slice_48 => slice_48
#   sqrt_1 => sqrt_1
#   stack_13 => view_126
#   sum_29 => sum_29
#   view_203 => view_203
#   view_204 => view_204
#   view_206 => view_206
#   view_209 => view_209
#   view_212 => view_212
#   view_215 => view_215
#   view_217 => view_217
#   view_219 => view_219
#   view_222 => view_222
#   view_225 => view_225
#   view_228 => view_228
#   view_231 => view_231
#   view_233 => view_233
#   view_264 => view_264
#   view_265 => view_265
#   view_267 => view_267
#   view_268 => view_268
#   view_270 => view_270
#   view_271 => view_271
#   view_273 => view_273
#   view_274 => view_274
#   view_275 => view_275
#   view_276 => view_276
#   where_11 => where_11
# Graph fragment:
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_51]
#   %bmm_67 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_67]
#   %bmm_71 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_71]
#   %bmm_65 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_65]
#   %bmm_69 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_69]
#   %add_59 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_59]
#   %bmm_88 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_88]
#   %bmm_94 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_94]
#   %bmm_90 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_90]
#   %bmm_92 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_92]
#   %bmm_91 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_91]
#   %bmm_95 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_95]
#   %bmm_89 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_89]
#   %bmm_93 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_93]
#   %add_80 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_80]
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_2]
#   %sum_29 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1024, 1024, 1024]cuda:0" = PlaceHolder[target=sum_29]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_12 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 1), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_206 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_56, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_209 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_58, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_212 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_60, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_47 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_209, %view_212), kwargs = {})
#   %view_215 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_62, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_49 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_206, %view_215), kwargs = {})
#   %cat_36 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_49, %add_47], 3), kwargs = {})
#   %view_217 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_36, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_3 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_217, 1, 0, 3), kwargs = {})
#   %add_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_12, %slice_scatter_default_3), kwargs = {})
#   %view_219 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_51, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_15 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_219, 2, 0), kwargs = {})
#   %full_default_13 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_5 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_13, %select_15, 1, 0, 2), kwargs = {})
#   %slice_48 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_5, 1, 0, 1), kwargs = {})
#   %slice_scatter_default_6 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %slice_48, 1, 0, 1), kwargs = {})
#   %view_222 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_65, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_225 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_67, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_228 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_69, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_55 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_222, %view_228), kwargs = {})
#   %view_231 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_71, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_57 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_225, %view_231), kwargs = {})
#   %cat_39 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_57, %add_55], 3), kwargs = {})
#   %view_233 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_39, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_233, 1, 2, 9223372036854775807, 2), kwargs = {})
#   %add_59 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_6, %slice_scatter_default_8), kwargs = {})
#   %view_264 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_88, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_265 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_89, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_267 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_90, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_268 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_91, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_270 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_92, [4, 2, 64, 2, 2]), kwargs = {})
#   %add_75 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_267, %view_270), kwargs = {})
#   %view_271 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_93, [4, 2, 64, 2, 2]), kwargs = {})
#   %add_76 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_265, %view_271), kwargs = {})
#   %view_273 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_94, [4, 2, 64, 2, 2]), kwargs = {})
#   %add_77 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_264, %view_273), kwargs = {})
#   %view_274 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_95, [4, 2, 64, 2, 2]), kwargs = {})
#   %add_78 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_268, %view_274), kwargs = {})
#   %cat_44 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_77, %add_75], 3), kwargs = {})
#   %view_275 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_44, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %cat_45 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_78, %add_76], 3), kwargs = {})
#   %view_276 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_45, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_15 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_275, 1, 0, 3, 2), kwargs = {})
#   %add_79 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_59, %slice_scatter_default_15), kwargs = {})
#   %slice_scatter_default_16 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %view_276, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %add_80 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_79, %slice_scatter_default_16), kwargs = {})
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %div_50 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_1, %sqrt_1), kwargs = {})
#   %neg_20 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%add_80,), kwargs = {})
#   %mul_87 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_20, %div_50), kwargs = {})
#   %div_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_80, %sqrt_1), kwargs = {})
#   %sum_29 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_87, [3, 4, 5], True), kwargs = {})
#   %mul_88 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_1, 2), kwargs = {})
#   %div_52 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_29, %mul_88), kwargs = {})
#   %gt_8 : Tensor "b8[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_2, 1e-38), kwargs = {})
#   %where_11 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_8, %div_52, %full_default_2), kwargs = {})
#   %expand_123 : Tensor "f32[4, 4, 64, 2, 2, 2][256, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_11, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %pow_25 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_126, 1.0), kwargs = {})
#   %mul_89 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_25, 2.0), kwargs = {})
#   %mul_90 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_123, %mul_89), kwargs = {})
#   %add_81 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_51, %mul_90), kwargs = {})
#   return %add_59,%add_80,%sum_29,%add_81
triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17 = async_compile.triton('triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17', '''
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
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'in_ptr13': '*fp32', 'in_ptr14': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]], (15,): [['tt.divisibility', 16]], (16,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 15, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 4096, 'r0_': 212992}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, in_ptr13, in_ptr14, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 1024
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
    x1 = ((xindex // 64) % 4)
    r0_7 = r0_index
    x0 = (xindex % 64)
    x2 = xindex // 256
    x6 = xindex
    r0_8 = r0_index // 2
    r0_3 = (r0_index % 2)
    r0_4 = ((r0_index // 2) % 2)
    r0_5 = r0_index // 4
    tmp104 = tl.load(in_ptr13 + (r0_7 + 8*x6), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp105 = tl.load(in_ptr14 + (x6), xmask, eviction_policy='evict_last')
    tmp0 = (x1).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1, 1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (r0_7 + 8*x0 + 1024*x1 + 2048*x2), r0_mask & tmp3 & xmask, eviction_policy='evict_first', other=0.0)
    tmp5 = tl.full([1, 1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1, 1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = (((x6 // 64) % 2)).to(tl.int64)
    tmp10 = (tmp9).to(tl.int64)
    tmp11 = tl.full([1, 1], 0, tl.int64)
    tmp12 = tmp10 == tmp11
    tmp13 = tmp8 & tmp12
    tmp14 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp15 = tl.full([1, 1], 0, tl.int64)
    tmp16 = tmp14 >= tmp15
    tmp17 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp18 = (tmp17).to(tl.int64)
    tmp19 = tl.full([1, 1], 2, tl.int64)
    tmp20 = tmp18 < tmp19
    tmp21 = tmp20 & tmp13
    tmp22 = tl.load(in_ptr1 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp21 & xmask, eviction_policy='evict_last', other=0.0)
    tmp23 = tl.load(in_ptr2 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp21 & xmask, eviction_policy='evict_last', other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tmp14 >= tmp19
    tmp28 = tl.full([1, 1], 4, tl.int64)
    tmp29 = tmp14 < tmp28
    tmp30 = tmp27 & tmp13
    tmp31 = tl.load(in_ptr3 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_last', other=0.0)
    tmp32 = tl.load(in_ptr4 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*x2), r0_mask & tmp30 & xmask, eviction_policy='evict_last', other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tl.where(tmp20, tmp26, tmp35)
    tmp37 = tl.full(tmp36.shape, 0.0, tmp36.dtype)
    tmp38 = tl.where(tmp13, tmp36, tmp37)
    tmp39 = tl.where(tmp13, tmp38, tmp5)
    tmp40 = tmp6 + tmp39
    tmp41 = tl.full([1, 1], 3, tl.int64)
    tmp42 = tmp1 < tmp41
    tmp43 = tmp42 & tmp12
    tmp44 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp45 = tl.full([1, 1], 0, tl.int64)
    tmp46 = tmp44 >= tmp45
    tmp47 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp48 = (tmp47).to(tl.int64)
    tmp49 = tl.full([1, 1], 2, tl.int64)
    tmp50 = tmp48 < tmp49
    tmp51 = tmp50 & tmp43
    tmp52 = tl.load(in_ptr5 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp51 & xmask, eviction_policy='evict_first', other=0.0)
    tmp53 = tl.load(in_ptr6 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp51 & xmask, eviction_policy='evict_first', other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tmp44 >= tmp49
    tmp58 = tl.full([1, 1], 4, tl.int64)
    tmp59 = tmp44 < tmp58
    tmp60 = tmp57 & tmp43
    tmp61 = tl.load(in_ptr7 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp62 = tl.load(in_ptr8 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(x1 // 2) + 512*x2), r0_mask & tmp60 & xmask, eviction_policy='evict_first', other=0.0)
    tmp63 = tmp61 + tmp62
    tmp64 = tl.full(tmp63.shape, 0.0, tmp63.dtype)
    tmp65 = tl.where(tmp60, tmp63, tmp64)
    tmp66 = tl.where(tmp50, tmp56, tmp65)
    tmp67 = tl.full(tmp66.shape, 0.0, tmp66.dtype)
    tmp68 = tl.where(tmp43, tmp66, tmp67)
    tmp69 = tl.where(tmp43, tmp68, tmp5)
    tmp70 = tmp40 + tmp69
    tmp71 = tmp1 >= tmp2
    tmp72 = ((((-1) + x1) % 2)).to(tl.int64)
    tmp73 = (tmp72).to(tl.int64)
    tmp74 = tmp73 == tmp11
    tmp75 = tmp71 & tmp74
    tmp76 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int32)
    tmp77 = tl.full([1, 1], 0, tl.int64)
    tmp78 = tmp76 >= tmp77
    tmp79 = (tl.broadcast_to(r0_8, [XBLOCK, R0_BLOCK])).to(tl.int64)
    tmp80 = (tmp79).to(tl.int64)
    tmp81 = tl.full([1, 1], 2, tl.int64)
    tmp82 = tmp80 < tmp81
    tmp83 = tmp82 & tmp75
    tmp84 = tl.load(in_ptr9 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp83 & xmask, eviction_policy='evict_first', other=0.0)
    tmp85 = tl.load(in_ptr10 + (r0_3 + 2*(r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp83 & xmask, eviction_policy='evict_first', other=0.0)
    tmp86 = tmp84 + tmp85
    tmp87 = tl.full(tmp86.shape, 0.0, tmp86.dtype)
    tmp88 = tl.where(tmp83, tmp86, tmp87)
    tmp89 = tmp76 >= tmp81
    tmp90 = tl.full([1, 1], 4, tl.int64)
    tmp91 = tmp76 < tmp90
    tmp92 = tmp89 & tmp75
    tmp93 = tl.load(in_ptr11 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp94 = tl.load(in_ptr12 + (r0_3 + 2*((-2) + r0_4 + 2*r0_5) + 4*x0 + 256*(triton_helpers.div_floor_integer((-1) + x1,  2)) + 512*x2), r0_mask & tmp92 & xmask, eviction_policy='evict_first', other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tl.where(tmp82, tmp88, tmp97)
    tmp99 = tl.full(tmp98.shape, 0.0, tmp98.dtype)
    tmp100 = tl.where(tmp75, tmp98, tmp99)
    tmp101 = tl.where(tmp75, tmp100, tmp5)
    tmp102 = tmp70 + tmp101
    tmp103 = -tmp102
    tmp106 = tl.full([1, 1], 1e-38, tl.float32)
    tmp107 = tl.maximum(tmp105, tmp106, tl.PropagateNan.ALL)
    tmp108 = tl.sqrt_rn(tmp107)
    tmp109 = (tmp104 / tmp108)
    tmp110 = (tmp109 / tmp108)
    tmp111 = tmp103 * tmp110
    tmp112 = tl.broadcast_to(tmp111, [XBLOCK, R0_BLOCK])
    tmp114 = tl.where(r0_mask & xmask, tmp112, 0)
    tmp115 = tl.sum(tmp114, 1)[:, None].to(tl.float32)
    tmp116 = (tmp102 / tmp108)
    tmp117 = tmp105 > tmp106
    tmp118 = tl.full([1, 1], 2.0, tl.float32)
    tmp119 = tmp108 * tmp118
    tmp120 = (tmp115 / tmp119)
    tmp121 = tl.where(tmp117, tmp120, tmp5)
    tmp122 = tmp104 * tmp118
    tmp123 = tmp121 * tmp122
    tmp124 = tmp116 + tmp123
    tl.store(in_out_ptr0 + (r0_7 + 8*x6), tmp124, r0_mask & xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/5m/c5muvsk6mn4eg777ysjytjd563imqvyxkistk7ua7gisqqgu6d2v.py
# Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, neg_21], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.neg]
# Source node to ATen node mapping:
#   add_81 => add_81
#   clamp_min_1 => clamp_min_1
#   div_51 => div_51
#   div_52 => div_52
#   expand_123 => expand_123
#   full_default_2 => full_default_2
#   gt_8 => gt_8
#   mul_88 => mul_88
#   mul_89 => mul_89
#   mul_90 => mul_90
#   neg_21 => neg_21
#   pow_25 => pow_25
#   select_27 => select_27
#   sqrt_1 => sqrt_1
#   stack_13 => view_126
#   where_11 => where_11
# Graph fragment:
#   %add_81 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_81]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_51 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_80, %sqrt_1), kwargs = {})
#   %mul_88 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_1, 2), kwargs = {})
#   %div_52 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_29, %mul_88), kwargs = {})
#   %gt_8 : Tensor "b8[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_2, 1e-38), kwargs = {})
#   %where_11 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_8, %div_52, %full_default_2), kwargs = {})
#   %expand_123 : Tensor "f32[4, 4, 64, 2, 2, 2][256, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_11, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %pow_25 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_126, 1.0), kwargs = {})
#   %mul_89 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_25, 2.0), kwargs = {})
#   %mul_90 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_123, %mul_89), kwargs = {})
#   %add_81 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_51, %mul_90), kwargs = {})
#   %select_27 : Tensor "f32[4, 4, 64, 2, 2][2048, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_81, -3, 0), kwargs = {})
#   %neg_21 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_27,), kwargs = {})
#   return %neg_21
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_18 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_18', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_18', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 49152}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_18(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/n5/cn5n6omzc2qabz3jmzmc4sxttebi5unvv233flh73q5y5s5eisgk.py
# Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_11, full_default_8, slice_46, view_207, view_210, view_213, add_48, view_216, add_50, cat_37, view_218, add_52, view_278, view_279, view_281, view_282, view_284, add_82, view_285, add_83, view_287, add_84, view_288, add_85, cat_46, view_289, cat_47, view_290, add_86, add_87, clamp_min, sqrt, ends, div_54, neg_22, mul_91, sum_30], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum]
# Source node to ATen node mapping:
#   add_48 => add_48
#   add_50 => add_50
#   add_52 => add_52
#   add_82 => add_82
#   add_83 => add_83
#   add_84 => add_84
#   add_85 => add_85
#   add_86 => add_86
#   add_87 => add_87
#   cat_37 => cat_37
#   cat_46 => cat_46
#   cat_47 => cat_47
#   clamp_min => clamp_min
#   div_54 => div_54
#   ends => div
#   full_default_7 => full_default_7
#   full_default_8 => full_default_8
#   mul_91 => mul_91
#   neg_22 => neg_22
#   select_11 => select_11
#   slice_46 => slice_46
#   sqrt => sqrt
#   sum_30 => sum_30
#   view_203 => view_203
#   view_204 => view_204
#   view_207 => view_207
#   view_210 => view_210
#   view_213 => view_213
#   view_216 => view_216
#   view_218 => view_218
#   view_278 => view_278
#   view_279 => view_279
#   view_281 => view_281
#   view_282 => view_282
#   view_284 => view_284
#   view_285 => view_285
#   view_287 => view_287
#   view_288 => view_288
#   view_289 => view_289
#   view_290 => view_290
# Graph fragment:
#   %cat_35 : Tensor "f32[4, 7, 64, 4, 2][3584, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_35]
#   %bmm_59 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_59]
#   %bmm_63 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_63]
#   %bmm_57 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_57]
#   %bmm_61 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_61]
#   %add_52 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_52]
#   %bmm_96 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_96]
#   %bmm_102 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_102]
#   %bmm_98 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_98]
#   %bmm_100 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_100]
#   %bmm_99 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_99]
#   %bmm_103 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_103]
#   %bmm_97 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_97]
#   %bmm_101 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_101]
#   %add_87 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_87]
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=select_2]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %view_203 : Tensor "f32[4, 7, 64, 2, 2, 2][3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_35, [4, 7, 64, 2, 2, 2]), kwargs = {})
#   %full_default_7 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_203, 1, 0, -1), kwargs = {})
#   %view_204 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%slice_scatter_default, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_11 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_204, 2, 0), kwargs = {})
#   %full_default_8 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_8, %select_11, 1, 0, 4), kwargs = {})
#   %slice_46 : Tensor "f32[4, 1, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_1, 1, 0, 1), kwargs = {})
#   %slice_scatter_default_2 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %slice_46, 1, 0, 1), kwargs = {})
#   %view_207 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_57, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_210 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_59, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_213 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_61, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_48 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_207, %view_213), kwargs = {})
#   %view_216 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_63, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_50 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_210, %view_216), kwargs = {})
#   %cat_37 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_50, %add_48], 3), kwargs = {})
#   %view_218 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_37, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_4 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_218, 1, 2, 9223372036854775807, 2), kwargs = {})
#   %add_52 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_2, %slice_scatter_default_4), kwargs = {})
#   %view_278 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_96, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_279 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_97, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_281 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_98, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_282 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_99, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_284 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_100, [4, 4, 64, 2, 2]), kwargs = {})
#   %add_82 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_281, %view_284), kwargs = {})
#   %view_285 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_101, [4, 4, 64, 2, 2]), kwargs = {})
#   %add_83 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_279, %view_285), kwargs = {})
#   %view_287 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_102, [4, 4, 64, 2, 2]), kwargs = {})
#   %add_84 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_278, %view_287), kwargs = {})
#   %view_288 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_103, [4, 4, 64, 2, 2]), kwargs = {})
#   %add_85 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_282, %view_288), kwargs = {})
#   %cat_46 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_84, %add_82], 3), kwargs = {})
#   %view_289 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_46, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %cat_47 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_85, %add_83], 3), kwargs = {})
#   %view_290 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_47, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_17 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_289, 1, 0, 7, 2), kwargs = {})
#   %add_86 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_52, %slice_scatter_default_17), kwargs = {})
#   %slice_scatter_default_18 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_7, %view_290, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %add_87 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_86, %slice_scatter_default_18), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %div_54 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div, %sqrt), kwargs = {})
#   %neg_22 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%add_87,), kwargs = {})
#   %mul_91 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_22, %div_54), kwargs = {})
#   %sum_30 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_91, [3, 4, 5], True), kwargs = {})
#   return %add_52,%add_87,%sum_30
triton_per_fused_add_clamp_min_div_mul_neg_select_slice_slice_backward_sqrt_stack_sum_view_19 = async_compile.triton('triton_per_fused_add_clamp_min_div_mul_neg_select_slice_slice_backward_sqrt_stack_sum_view_19', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/rf/crfsoe5dglkf533hww2dnlqkhxbglyu5lvw3of2zbdkuchorbtct.py
# Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22, full_default_3, view_200, add_35, view_201, select_7, select_8, unsqueeze_30, expand_113, mul_48, mul_50, unsqueeze_31, expand_114, neg_7, mul_52, add_36, mul_54, add_38, cat_33, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add, aten.select_backward, aten.view, aten.select, aten.unsqueeze, aten.neg, aten.stack]
# Source node to ATen node mapping:
#   add_22 => add_22
#   add_35 => add_35
#   add_36 => add_36
#   add_38 => add_38
#   add_88 => add_88
#   add_89 => add_89
#   cat_33 => cat_33
#   clamp_min => clamp_min
#   clamp_min_8 => clamp_min_8
#   div_14 => div_14
#   div_15 => div_15
#   div_55 => div_55
#   div_56 => div_56
#   expand_112 => expand_112
#   expand_113 => expand_113
#   expand_114 => expand_114
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_3 => full_default_3
#   full_default_33 => full_default_33
#   gt_1 => gt_1
#   gt_9 => gt_9
#   mul_23 => mul_23
#   mul_24 => mul_24
#   mul_25 => mul_25
#   mul_48 => mul_48
#   mul_50 => mul_50
#   mul_52 => mul_52
#   mul_54 => mul_54
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   neg_7 => neg_7
#   pow_14 => pow_14
#   pow_26 => pow_26
#   select_7 => select_7
#   select_8 => select_8
#   sqrt => sqrt
#   sqrt_8 => sqrt_8
#   square_12 => pow_13
#   sum_13 => sum_13
#   unsqueeze_30 => unsqueeze_30
#   unsqueeze_31 => unsqueeze_31
#   view_200 => view_200
#   view_201 => view_201
#   view_202 => view_202
#   where_12 => where_12
#   where_2 => where_2
# Graph fragment:
#   %add_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0" = PlaceHolder[target=add_22]
#   %cat_31 : Tensor "f32[4, 128, 64, 4][32768, 256, 4, 1]cuda:0" = PlaceHolder[target=cat_31]
#   %unsqueeze_20 : Tensor "f32[4, 8, 1, 64, 1, 2][2048, 256, 256, 4, 4, 2]cuda:0" = PlaceHolder[target=unsqueeze_20]
#   %unsqueeze_19 : Tensor "f32[4, 8, 1, 64, 1, 2][2048, 256, 256, 4, 4, 2]cuda:0" = PlaceHolder[target=unsqueeze_19]
#   %cat_33 : Tensor "f32[4, 8, 16, 64, 4, 2][65536, 8192, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_33]
#   %add_87 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_87]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %sum_30 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 2048, 2048, 2048]cuda:0" = PlaceHolder[target=sum_30]
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=select_2]
#   %pow_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 2), kwargs = {})
#   %sum_13 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_13, [-2, -1], True), kwargs = {})
#   %clamp_min_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_13, 1e-38), kwargs = {})
#   %sqrt_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_8,), kwargs = {})
#   %div_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%tangents_2, %sqrt_8), kwargs = {})
#   %mul_23 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt_8, 2), kwargs = {})
#   %div_15 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_14, %mul_23), kwargs = {})
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %gt_1 : Tensor "b8[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_13, 1e-38), kwargs = {})
#   %where_2 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_1, %div_15, %full_default_2), kwargs = {})
#   %expand_112 : Tensor "f32[4, 64, 2, 2][64, 1, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_2, [4, 64, 2, 2]), kwargs = {})
#   %pow_14 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 1.0), kwargs = {})
#   %mul_24 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_14, 2.0), kwargs = {})
#   %mul_25 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_112, %mul_24), kwargs = {})
#   %add_22 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_14, %mul_25), kwargs = {})
#   %full_default_3 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.full.default](args = ([4, 128, 64, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_3, %add_22, 1, -1), kwargs = {})
#   %view_200 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_31, [4, 128, 64, 2, 2]), kwargs = {})
#   %add_35 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_scatter_default, %view_200), kwargs = {})
#   %view_201 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_35, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %select_7 : Tensor "f32[4, 8, 16, 64, 2][32768, 4096, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_201, -1, 0), kwargs = {})
#   %select_8 : Tensor "f32[4, 8, 16, 64, 2][32768, 4096, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_201, -1, 1), kwargs = {})
#   %unsqueeze_30 : Tensor "f32[4, 8, 16, 64, 2, 1][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_8, -1), kwargs = {})
#   %expand_113 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 0]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_30, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %mul_48 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_113, %unsqueeze_19), kwargs = {})
#   %mul_50 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_113, %unsqueeze_20), kwargs = {})
#   %unsqueeze_31 : Tensor "f32[4, 8, 16, 64, 2, 1][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_7, -1), kwargs = {})
#   %expand_114 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 0]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_31, [4, 8, 16, 64, 2, 2]), kwargs = {})
#   %neg_7 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%expand_114,), kwargs = {})
#   %mul_52 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_7, %unsqueeze_20), kwargs = {})
#   %add_36 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_48, %mul_52), kwargs = {})
#   %mul_54 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_114, %unsqueeze_19), kwargs = {})
#   %add_38 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_50, %mul_54), kwargs = {})
#   %cat_33 : Tensor "f32[4, 8, 16, 64, 4, 2][65536, 8192, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_38, %add_36], 4), kwargs = {})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   return %cat_33,%add_89
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 262144}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 16, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2244608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, xnumel, XBLOCK : tl.constexpr):
    xnumel = 262144
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 4)
    x9 = ((xindex // 512) % 128)
    x2 = ((xindex // 8) % 64)
    x5 = xindex // 65536
    x10 = xindex // 8
    x0 = (xindex % 2)
    x7 = xindex // 8192
    x11 = xindex
    x3 = ((xindex // 512) % 16)
    x8 = (xindex % 512)
    tmp53 = tl.load(in_ptr4 + (x8 + 512*x7), None, eviction_policy='evict_last')
    tmp54 = tl.load(in_ptr5 + (x2 + 64*x7), None, eviction_policy='evict_last')
    tmp60 = tl.load(in_ptr6 + (x2 + 64*x7), None, eviction_policy='evict_last')
    tmp66 = tl.load(in_ptr7 + (x8 + 8192*x7), None, eviction_policy='evict_last')
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x9).to(tl.int32)
    tmp8 = tl.full([1], 127, tl.int32)
    tmp9 = tmp7 == tmp8
    tmp10 = tl.load(in_ptr0 + (1 + 2*(x1) + 4*x2 + 256*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.full([1], 0.0, tl.float32)
    tmp12 = tl.where(tmp9, tmp10, tmp11)
    tmp13 = tl.load(in_ptr1 + (1 + 2*(x1) + 4*x10), tmp6, eviction_policy='evict_last', other=0.0)
    tmp14 = tmp12 + tmp13
    tmp15 = tl.load(in_ptr2 + (2*x0 + 4*x2 + 256*x7), tmp6, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tl.load(in_ptr0 + (2*(x1) + 4*x2 + 256*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.where(tmp9, tmp17, tmp11)
    tmp19 = tl.load(in_ptr1 + (2*(x1) + 4*x10), tmp6, eviction_policy='evict_last', other=0.0)
    tmp20 = tmp18 + tmp19
    tmp21 = tl.load(in_ptr3 + (2*x0 + 4*x2 + 256*x7), tmp6, eviction_policy='evict_last', other=0.0)
    tmp22 = tmp20 * tmp21
    tmp23 = tmp16 + tmp22
    tmp24 = tl.full(tmp23.shape, 0.0, tmp23.dtype)
    tmp25 = tl.where(tmp6, tmp23, tmp24)
    tmp26 = tmp0 >= tmp5
    tmp27 = tl.full([1], 4, tl.int64)
    tmp28 = tmp0 < tmp27
    tmp29 = (x9).to(tl.int32)
    tmp30 = tl.full([1], 127, tl.int32)
    tmp31 = tmp29 == tmp30
    tmp32 = tl.load(in_ptr0 + (1 + 2*((-2) + x1) + 4*x2 + 256*x5), tmp26, eviction_policy='evict_last', other=0.0)
    tmp33 = tl.full([1], 0.0, tl.float32)
    tmp34 = tl.where(tmp31, tmp32, tmp33)
    tmp35 = tl.load(in_ptr1 + (1 + 2*((-2) + x1) + 4*x10), tmp26, eviction_policy='evict_last', other=0.0)
    tmp36 = tmp34 + tmp35
    tmp37 = tl.load(in_ptr3 + (2*x0 + 4*x2 + 256*x7), tmp26, eviction_policy='evict_last', other=0.0)
    tmp38 = tmp36 * tmp37
    tmp39 = tl.load(in_ptr0 + (2*((-2) + x1) + 4*x2 + 256*x5), tmp26, eviction_policy='evict_last', other=0.0)
    tmp40 = tl.where(tmp31, tmp39, tmp33)
    tmp41 = tl.load(in_ptr1 + (2*((-2) + x1) + 4*x10), tmp26, eviction_policy='evict_last', other=0.0)
    tmp42 = tmp40 + tmp41
    tmp43 = -tmp42
    tmp44 = tl.load(in_ptr2 + (2*x0 + 4*x2 + 256*x7), tmp26, eviction_policy='evict_last', other=0.0)
    tmp45 = tmp43 * tmp44
    tmp46 = tmp38 + tmp45
    tmp47 = tl.full(tmp46.shape, 0.0, tmp46.dtype)
    tmp48 = tl.where(tmp26, tmp46, tmp47)
    tmp49 = tl.where(tmp6, tmp25, tmp48)
    tmp50 = (x3).to(tl.int32)
    tmp51 = tl.full([1], 15, tl.int32)
    tmp52 = tmp50 == tmp51
    tmp55 = tl.full([1], 1e-38, tl.float32)
    tmp56 = tl.maximum(tmp54, tmp55, tl.PropagateNan.ALL)
    tmp57 = tl.sqrt_rn(tmp56)
    tmp58 = (tmp53 / tmp57)
    tmp59 = tmp54 > tmp55
    tmp61 = tl.full([1], 2.0, tl.float32)
    tmp62 = tmp57 * tmp61
    tmp63 = (tmp60 / tmp62)
    tmp64 = tl.full([1], 0.0, tl.float32)
    tmp65 = tl.where(tmp59, tmp63, tmp64)
    tmp67 = tmp66 * tmp61
    tmp68 = tmp65 * tmp67
    tmp69 = tmp58 + tmp68
    tmp70 = tl.where(tmp52, tmp69, tmp64)
    tmp71 = tmp49 + tmp70
    tl.store(in_out_ptr0 + (x11), tmp71, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/p3/cp3afr42ou36rizmht5nq7kfeaj6rjj7fzn4ukvpsmj6wgtoemrz.py
# Topologically Sorted Source Nodes: [add_40, select_9, select_10, unsqueeze_34, expand_116, mul_59, sum_20, mul_61, sum_21, unsqueeze_35, expand_117, neg_9, mul_63, sum_22, mul_65, sum_23], Original ATen: [aten.add, aten.select, aten.unsqueeze, aten.expand, aten.mul, aten.sum, aten.neg]
# Source node to ATen node mapping:
#   add_40 => add_40
#   expand_116 => expand_116
#   expand_117 => expand_117
#   mul_59 => mul_59
#   mul_61 => mul_61
#   mul_63 => mul_63
#   mul_65 => mul_65
#   neg_9 => neg_9
#   select_10 => select_10
#   select_9 => select_9
#   sum_20 => sum_20
#   sum_21 => sum_21
#   sum_22 => sum_22
#   sum_23 => sum_23
#   unsqueeze_34 => unsqueeze_34
#   unsqueeze_35 => unsqueeze_35
# Graph fragment:
#   %div_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=div_27]
#   %mul_58 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=mul_58]
#   %getitem_59 : Tensor "f32[4, 7, 64, 2, 2][4096, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=getitem_59]
#   %getitem_58 : Tensor "f32[4, 7, 64, 2, 2][4096, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=getitem_58]
#   %add_40 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_27, %mul_58), kwargs = {})
#   %select_9 : Tensor "f32[4, 7, 64, 2][1792, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%add_40, -1, 0), kwargs = {})
#   %select_10 : Tensor "f32[4, 7, 64, 2][1792, 256, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%add_40, -1, 1), kwargs = {})
#   %unsqueeze_34 : Tensor "f32[4, 7, 64, 2, 1][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_10, -1), kwargs = {})
#   %expand_116 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 0]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_34, [4, 7, 64, 2, 2]), kwargs = {})
#   %mul_59 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_116, %getitem_59), kwargs = {})
#   %sum_20 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_59, [1, 3], True), kwargs = {})
#   %mul_61 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_116, %getitem_58), kwargs = {})
#   %sum_21 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_61, [1, 3], True), kwargs = {})
#   %unsqueeze_35 : Tensor "f32[4, 7, 64, 2, 1][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_9, -1), kwargs = {})
#   %expand_117 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 0]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.expand.default](args = (%unsqueeze_35, [4, 7, 64, 2, 2]), kwargs = {})
#   %neg_9 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%expand_117,), kwargs = {})
#   %mul_63 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_9, %getitem_59), kwargs = {})
#   %sum_22 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_63, [1, 3], True), kwargs = {})
#   %mul_65 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_117, %getitem_58), kwargs = {})
#   %sum_23 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_65, [1, 3], True), kwargs = {})
#   return %sum_20,%sum_21,%sum_22,%sum_23
triton_per_fused_add_expand_mul_neg_select_sum_unsqueeze_21 = async_compile.triton('triton_per_fused_add_expand_mul_neg_select_sum_unsqueeze_21', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 512, 'r0_': 16},
    reduction_hint=ReductionHint.DEFAULT,
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_expand_mul_neg_select_sum_unsqueeze_21', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 6, 'num_store': 4, 'num_reduction': 4, 'autotune_hints': (), 'tiling_scores': {'x': 73728, 'r0_': 0}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_expand_mul_neg_select_sum_unsqueeze_21(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, out_ptr2, out_ptr3, xnumel, r0_numel, XBLOCK : tl.constexpr):
    xnumel = 512
    r0_numel = 14
    R0_BLOCK: tl.constexpr = 16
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
    r0_3 = (r0_index % 2)
    r0_4 = r0_index // 2
    x1 = ((xindex // 2) % 64)
    x2 = xindex // 128
    x0 = (xindex % 2)
    x5 = xindex
    tmp0 = tl.load(in_ptr0 + (1 + 2*r0_3 + 4*x1 + 256*r0_4 + 1792*x2), r0_mask & xmask, eviction_policy='evict_last', other=0.0)
    tmp1 = tl.load(in_ptr1 + (1 + 2*r0_3 + 4*x1 + 256*r0_4 + 1792*x2), r0_mask & xmask, eviction_policy='evict_last', other=0.0)
    tmp3 = tl.load(in_ptr2 + (x0 + 2*r0_3 + 8*x1 + 512*r0_4 + 4096*x2), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tl.load(in_ptr3 + (x0 + 2*r0_3 + 8*x1 + 512*r0_4 + 4096*x2), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp15 = tl.load(in_ptr0 + (2*r0_3 + 4*x1 + 256*r0_4 + 1792*x2), r0_mask & xmask, eviction_policy='evict_last', other=0.0)
    tmp16 = tl.load(in_ptr1 + (2*r0_3 + 4*x1 + 256*r0_4 + 1792*x2), r0_mask & xmask, eviction_policy='evict_last', other=0.0)
    tmp2 = tmp0 + tmp1
    tmp4 = tmp2 * tmp3
    tmp5 = tl.broadcast_to(tmp4, [XBLOCK, R0_BLOCK])
    tmp7 = tl.where(r0_mask & xmask, tmp5, 0)
    tmp8 = tl.sum(tmp7, 1)[:, None].to(tl.float32)
    tmp10 = tmp2 * tmp9
    tmp11 = tl.broadcast_to(tmp10, [XBLOCK, R0_BLOCK])
    tmp13 = tl.where(r0_mask & xmask, tmp11, 0)
    tmp14 = tl.sum(tmp13, 1)[:, None].to(tl.float32)
    tmp17 = tmp15 + tmp16
    tmp18 = -tmp17
    tmp19 = tmp18 * tmp3
    tmp20 = tl.broadcast_to(tmp19, [XBLOCK, R0_BLOCK])
    tmp22 = tl.where(r0_mask & xmask, tmp20, 0)
    tmp23 = tl.sum(tmp22, 1)[:, None].to(tl.float32)
    tmp24 = tmp17 * tmp9
    tmp25 = tl.broadcast_to(tmp24, [XBLOCK, R0_BLOCK])
    tmp27 = tl.where(r0_mask & xmask, tmp25, 0)
    tmp28 = tl.sum(tmp27, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (x5), tmp8, xmask)
    tl.store(out_ptr1 + (x5), tmp14, xmask)
    tl.store(out_ptr2 + (x5), tmp23, xmask)
    tl.store(out_ptr3 + (x5), tmp28, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/t3/ct34o2ayjd2sylndz5cdfah75svoezhar2tc7j6733bn3tybvyel.py
# Topologically Sorted Source Nodes: [add_37, add_39, squeeze, squeeze_1, unsqueeze_32, unsqueeze_33, cat_32, squeeze_2, slice_44, add_42, add_44, squeeze_3, squeeze_4, unsqueeze_36, unsqueeze_37, cat_34, add_45], Original ATen: [aten.add, aten.squeeze, aten.stack, aten.slice]
# Source node to ATen node mapping:
#   add_37 => add_37
#   add_39 => add_39
#   add_42 => add_42
#   add_44 => add_44
#   add_45 => add_45
#   cat_32 => cat_32
#   cat_34 => cat_34
#   slice_44 => slice_44
#   squeeze => squeeze
#   squeeze_1 => squeeze_1
#   squeeze_2 => squeeze_2
#   squeeze_3 => squeeze_3
#   squeeze_4 => squeeze_4
#   unsqueeze_32 => unsqueeze_32
#   unsqueeze_33 => unsqueeze_33
#   unsqueeze_36 => unsqueeze_36
#   unsqueeze_37 => unsqueeze_37
# Graph fragment:
#   %sum_15 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_15]
#   %sum_18 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_18]
#   %sum_16 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_16]
#   %sum_17 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 4096, 2, 4096, 1]cuda:0" = PlaceHolder[target=sum_17]
#   %sum_20 : Tensor "f32[4, 1, 64, 1, 2][128, 512, 2, 512, 1]cuda:0" = PlaceHolder[target=sum_20]
#   %sum_23 : Tensor "f32[4, 1, 64, 1, 2][128, 512, 2, 512, 1]cuda:0" = PlaceHolder[target=sum_23]
#   %sum_21 : Tensor "f32[4, 1, 64, 1, 2][128, 512, 2, 512, 1]cuda:0" = PlaceHolder[target=sum_21]
#   %sum_22 : Tensor "f32[4, 1, 64, 1, 2][128, 512, 2, 512, 1]cuda:0" = PlaceHolder[target=sum_22]
#   %add_37 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_16, %sum_17), kwargs = {})
#   %add_39 : Tensor "f32[4, 8, 1, 64, 1, 2][1024, 128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_15, %sum_18), kwargs = {})
#   %squeeze : Tensor "f32[4, 8, 1, 64, 2][1024, 128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_37, -2), kwargs = {})
#   %squeeze_1 : Tensor "f32[4, 8, 1, 64, 2][1024, 128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_39, -2), kwargs = {})
#   %unsqueeze_32 : Tensor "f32[4, 8, 1, 64, 2, 1][1024, 128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze_1, 5), kwargs = {})
#   %unsqueeze_33 : Tensor "f32[4, 8, 1, 64, 2, 1][1024, 128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze, 5), kwargs = {})
#   %cat_32 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_32, %unsqueeze_33], -1), kwargs = {})
#   %squeeze_2 : Tensor "f32[4, 8, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.squeeze.dim](args = (%cat_32, 2), kwargs = {})
#   %slice_44 : Tensor "f32[4, 1, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%squeeze_2, 1, 0, 1), kwargs = {})
#   %add_42 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_21, %sum_22), kwargs = {})
#   %add_44 : Tensor "f32[4, 1, 64, 1, 2][128, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_20, %sum_23), kwargs = {})
#   %squeeze_3 : Tensor "f32[4, 1, 64, 2][128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_42, -2), kwargs = {})
#   %squeeze_4 : Tensor "f32[4, 1, 64, 2][128, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_44, -2), kwargs = {})
#   %unsqueeze_36 : Tensor "f32[4, 1, 64, 2, 1][128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze_4, 4), kwargs = {})
#   %unsqueeze_37 : Tensor "f32[4, 1, 64, 2, 1][128, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%squeeze_3, 4), kwargs = {})
#   %cat_34 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_36, %unsqueeze_37], -1), kwargs = {})
#   %add_45 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_44, %cat_34), kwargs = {})
#   return %add_45
triton_poi_fused_add_slice_squeeze_stack_22 = async_compile.triton('triton_poi_fused_add_slice_squeeze_stack_22', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_slice_squeeze_stack_22', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 8, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 24576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_slice_squeeze_stack_22(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 128)
    x2 = xindex // 256
    x3 = xindex // 2
    x4 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x1 + 1024*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (x1 + 1024*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 + tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 2, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x1 + 1024*x2), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp16 = tl.load(in_ptr3 + (x1 + 1024*x2), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tl.load(in_ptr4 + (x3), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp22 = tl.load(in_ptr5 + (x3), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp23 = tmp21 + tmp22
    tmp24 = tl.full(tmp23.shape, 0.0, tmp23.dtype)
    tmp25 = tl.where(tmp6, tmp23, tmp24)
    tmp26 = tl.load(in_ptr6 + (x3), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp27 = tl.load(in_ptr7 + (x3), tmp12 & xmask, eviction_policy='evict_last', other=0.0)
    tmp28 = tmp26 + tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp12, tmp28, tmp29)
    tmp31 = tl.where(tmp6, tmp25, tmp30)
    tmp32 = tmp20 + tmp31
    tl.store(out_ptr0 + (x4), tmp32, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/bv/cbvk3bukqjy5ca6r3vtalcr47v676hj7wz726vlf23yy2kmeixmn.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
# Source node to ATen node mapping:
#   add_88 => add_88
#   add_89 => add_89
#   clamp_min => clamp_min
#   clone_98 => clone_98
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_29 => select_29
#   select_32 => select_32
#   slice_53 => slice_53
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   where_12 => where_12
# Graph fragment:
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_89]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_29 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 0), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_19 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %select_29, 2, 0, 8), kwargs = {})
#   %slice_53 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_19, 2, 1, 8), kwargs = {})
#   %select_32 : Tensor "f32[4, 8, 7, 64, 2, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%slice_53, -3, 1), kwargs = {})
#   %clone_98 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_32,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_98
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_23 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_23', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_23', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 688128}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_23(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 57344
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = ((xindex // 256) % 7)
    x3 = xindex // 1792
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (1028 + x0 + 8*x1 + 1024*x2 + 8192*x3), None)
    tl.store(out_ptr0 + (x4), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/vn/cvnkzo7fxaf44sjii4njzc7ctfoqbzpjokrj55vmkxvgllrr6zsu.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, neg_23, clone_100], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
# Source node to ATen node mapping:
#   add_88 => add_88
#   add_89 => add_89
#   clamp_min => clamp_min
#   clone_100 => clone_100
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   neg_23 => neg_23
#   pow_26 => pow_26
#   select_29 => select_29
#   select_31 => select_31
#   slice_53 => slice_53
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   where_12 => where_12
# Graph fragment:
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_89]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_29 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 0), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_19 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %select_29, 2, 0, 8), kwargs = {})
#   %slice_53 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_19, 2, 1, 8), kwargs = {})
#   %select_31 : Tensor "f32[4, 8, 7, 64, 2, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%slice_53, -3, 0), kwargs = {})
#   %neg_23 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_31,), kwargs = {})
#   %clone_100 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_31,), kwargs = {memory_format: torch.contiguous_format})
#   return %neg_23,%clone_100
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_24 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_24', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_24', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1146880}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_24(in_ptr0, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 57344
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = ((xindex // 256) % 7)
    x3 = xindex // 1792
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (1024 + x0 + 8*x1 + 1024*x2 + 8192*x3), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x4), tmp1, None)
    tl.store(out_ptr1 + (x4), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/2a/c2aorbparf34altd6lxv2vackjhlt6biuqxqkvkevhgee2atpvht.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
# Source node to ATen node mapping:
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   cat_48 => cat_48
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   where_12 => where_12
# Graph fragment:
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_89]
#   %bmm_104 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_104]
#   %bmm_110 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_110]
#   %bmm_106 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_106]
#   %bmm_108 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_108]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   return %add_94
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_25 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_25', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_25', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2490368}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_25(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x6 = (xindex % 512)
    x7 = xindex // 512
    x4 = ((xindex // 512) % 8)
    x9 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x10 = ((xindex // 8) % 512)
    x2 = ((xindex // 4) % 2)
    x5 = xindex // 4096
    x11 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x6 + 1024*x7), None)
    tmp1 = (x4).to(tl.int64)
    tmp2 = (tmp1).to(tl.int64)
    tmp3 = tl.full([1], 7, tl.int64)
    tmp4 = tmp2 < tmp3
    tmp5 = (x9).to(tl.int32)
    tmp6 = tl.full([1], 0, tl.int64)
    tmp7 = tmp5 >= tmp6
    tmp8 = (x9).to(tl.int64)
    tmp9 = (tmp8).to(tl.int64)
    tmp10 = tl.full([1], 2, tl.int64)
    tmp11 = tmp9 < tmp10
    tmp12 = tmp11 & tmp4
    tmp13 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x10 + 1792*x5), tmp12, other=0.0)
    tmp14 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x10 + 1792*x5), tmp12, other=0.0)
    tmp15 = tmp13 + tmp14
    tmp16 = tl.full(tmp15.shape, 0.0, tmp15.dtype)
    tmp17 = tl.where(tmp12, tmp15, tmp16)
    tmp18 = tmp5 >= tmp10
    tmp19 = tl.full([1], 4, tl.int64)
    tmp20 = tmp5 < tmp19
    tmp21 = tmp18 & tmp4
    tmp22 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x10 + 1792*x5), tmp21, other=0.0)
    tmp23 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x10 + 1792*x5), tmp21, other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tl.where(tmp11, tmp17, tmp26)
    tmp28 = tl.full(tmp27.shape, 0.0, tmp27.dtype)
    tmp29 = tl.where(tmp4, tmp27, tmp28)
    tmp30 = tl.full([1], 0.0, tl.float32)
    tmp31 = tl.where(tmp4, tmp29, tmp30)
    tmp32 = tmp0 + tmp31
    tl.store(out_ptr0 + (x11), tmp32, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/bs/cbsitu4ubbwywddg3momqvw7yzpwou2cj2q2r5gy32rfsr74r4lm.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
# Source node to ATen node mapping:
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   cat_48 => cat_48
#   clamp_min => clamp_min
#   clone_101 => clone_101
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_33 => select_33
#   select_36 => select_36
#   slice_55 => slice_55
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   where_12 => where_12
# Graph fragment:
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_94]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_33 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 0), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_23 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %select_33, 2, 0, 4), kwargs = {})
#   %slice_55 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_23, 2, 1, 4), kwargs = {})
#   %select_36 : Tensor "f32[4, 8, 3, 64, 2, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%slice_55, -3, 1), kwargs = {})
#   %clone_101 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_36,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_101
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_26 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_26', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_26', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 294912}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_26(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = ((xindex // 256) % 3)
    x3 = xindex // 768
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (1028 + x0 + 8*x1 + 1024*x2 + 4096*x3), None)
    tl.store(out_ptr0 + (x4), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/v3/cv3fq56hvfq25l6btqxs4tacnvsrqcit6t5q4fxogxw2onmmsw6z.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, neg_24, clone_103], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
# Source node to ATen node mapping:
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   cat_48 => cat_48
#   clamp_min => clamp_min
#   clone_103 => clone_103
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   neg_24 => neg_24
#   pow_26 => pow_26
#   select_30 => select_30
#   select_33 => select_33
#   select_35 => select_35
#   slice_55 => slice_55
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   where_12 => where_12
# Graph fragment:
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_94]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_33 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 0), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_23 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %select_33, 2, 0, 4), kwargs = {})
#   %slice_55 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_23, 2, 1, 4), kwargs = {})
#   %select_35 : Tensor "f32[4, 8, 3, 64, 2, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%slice_55, -3, 0), kwargs = {})
#   %neg_24 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_35,), kwargs = {})
#   %clone_103 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_35,), kwargs = {memory_format: torch.contiguous_format})
#   return %neg_24,%clone_103
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_27 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_27', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_27', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 491520}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_27(in_ptr0, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = ((xindex // 256) % 3)
    x3 = xindex // 768
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (1024 + x0 + 8*x1 + 1024*x2 + 4096*x3), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x4), tmp1, None)
    tl.store(out_ptr1 + (x4), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/zk/czkgvvqndvpzof3c3w4pgxhbkqph2sene6a2fxdldz5dyae62bid.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   where_12 => where_12
# Graph fragment:
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_94]
#   %bmm_112 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_112]
#   %bmm_118 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_118]
#   %bmm_114 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_114]
#   %bmm_116 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_116]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   return %add_100
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_28 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_28', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_28', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1179648}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_28(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x6 = (xindex % 512)
    x7 = xindex // 512
    x4 = ((xindex // 512) % 4)
    x9 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x10 = ((xindex // 8) % 256)
    x2 = ((xindex // 4) % 2)
    x5 = xindex // 2048
    x11 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x6 + 1024*x7), None)
    tmp1 = (x4).to(tl.int64)
    tmp2 = (tmp1).to(tl.int64)
    tmp3 = tl.full([1], 3, tl.int64)
    tmp4 = tmp2 < tmp3
    tmp5 = (x9).to(tl.int32)
    tmp6 = tl.full([1], 0, tl.int64)
    tmp7 = tmp5 >= tmp6
    tmp8 = (x9).to(tl.int64)
    tmp9 = (tmp8).to(tl.int64)
    tmp10 = tl.full([1], 2, tl.int64)
    tmp11 = tmp9 < tmp10
    tmp12 = tmp11 & tmp4
    tmp13 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x10 + 768*x5), tmp12, other=0.0)
    tmp14 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x10 + 768*x5), tmp12, other=0.0)
    tmp15 = tmp13 + tmp14
    tmp16 = tl.full(tmp15.shape, 0.0, tmp15.dtype)
    tmp17 = tl.where(tmp12, tmp15, tmp16)
    tmp18 = tmp5 >= tmp10
    tmp19 = tl.full([1], 4, tl.int64)
    tmp20 = tmp5 < tmp19
    tmp21 = tmp18 & tmp4
    tmp22 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x10 + 768*x5), tmp21, other=0.0)
    tmp23 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x10 + 768*x5), tmp21, other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tl.where(tmp11, tmp17, tmp26)
    tmp28 = tl.full(tmp27.shape, 0.0, tmp27.dtype)
    tmp29 = tl.where(tmp4, tmp27, tmp28)
    tmp30 = tl.full([1], 0.0, tl.float32)
    tmp31 = tl.where(tmp4, tmp29, tmp30)
    tmp32 = tmp0 + tmp31
    tl.store(out_ptr0 + (x11), tmp32, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/dv/cdv4i2clbrtxcacboz5itutnjon3soeqxcsebkoq7dnknpcmtzeb.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   clamp_min => clamp_min
#   clone_104 => clone_104
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_37 => select_37
#   select_40 => select_40
#   slice_57 => slice_57
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   where_12 => where_12
# Graph fragment:
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_100]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_37 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 0), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_27 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %select_37, 2, 0, 2), kwargs = {})
#   %slice_57 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_27, 2, 1, 2), kwargs = {})
#   %select_40 : Tensor "f32[4, 8, 1, 64, 2, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%slice_57, -3, 1), kwargs = {})
#   %clone_104 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_40,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_104
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_29 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_29', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_29', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_29(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (1028 + x0 + 8*x1 + 2048*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/46/c46gyrbdzhp226yekr6nnsnmu73b74qgtpfvxhfkewhlybgbrd3s.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, neg_25, clone_106], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   clamp_min => clamp_min
#   clone_106 => clone_106
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   neg_25 => neg_25
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_37 => select_37
#   select_39 => select_39
#   slice_57 => slice_57
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   where_12 => where_12
# Graph fragment:
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_100]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_37 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 0), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_27 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %select_37, 2, 0, 2), kwargs = {})
#   %slice_57 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_27, 2, 1, 2), kwargs = {})
#   %select_39 : Tensor "f32[4, 8, 1, 64, 2, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%slice_57, -3, 0), kwargs = {})
#   %neg_25 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_39,), kwargs = {})
#   %clone_106 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%select_39,), kwargs = {memory_format: torch.contiguous_format})
#   return %neg_25,%clone_106
triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_30 = async_compile.triton('triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_30', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_30', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 163840}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_30(in_ptr0, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (1024 + x0 + 8*x1 + 2048*x2), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x3), tmp1, None)
    tl.store(out_ptr1 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/v7/cv7u3zouqgyuz4zzsf2cf4rczcoozm6nr7jj6mfcunwousrxruul.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_102 => add_102
#   add_104 => add_104
#   add_106 => add_106
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   cat_52 => cat_52
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_38 => select_38
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   view_323 => view_323
#   view_326 => view_326
#   view_329 => view_329
#   view_332 => view_332
#   view_334 => view_334
#   where_12 => where_12
# Graph fragment:
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_100]
#   %bmm_120 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_120]
#   %bmm_126 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_126]
#   %bmm_122 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_122]
#   %bmm_124 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_124]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_38 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 1), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_323 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_120, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_326 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_122, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_329 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_124, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_102 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_326, %view_329), kwargs = {})
#   %view_332 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_126, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_104 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_323, %view_332), kwargs = {})
#   %cat_52 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_104, %add_102], 4), kwargs = {})
#   %view_334 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_52, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_29 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_334, 2, 0, 1), kwargs = {})
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_38, %slice_scatter_default_29), kwargs = {})
#   return %add_106
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_31 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_31', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ug/cug64j2hzjkguqofmzotazdhm6njgt7gmtorwzifvzmqb7dz5zdl.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_102 => add_102
#   add_104 => add_104
#   add_106 => add_106
#   add_108 => add_108
#   add_110 => add_110
#   add_112 => add_112
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   cat_52 => cat_52
#   cat_54 => cat_54
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   full_default_46 => full_default_46
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_38 => select_38
#   select_42 => select_42
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   view_323 => view_323
#   view_326 => view_326
#   view_329 => view_329
#   view_332 => view_332
#   view_334 => view_334
#   view_336 => view_336
#   view_338 => view_338
#   view_341 => view_341
#   view_344 => view_344
#   view_347 => view_347
#   view_349 => view_349
#   where_12 => where_12
# Graph fragment:
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_106]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_38 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 1), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_323 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_120, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_326 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_122, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_329 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_124, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_102 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_326, %view_329), kwargs = {})
#   %view_332 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_126, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_104 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_323, %view_332), kwargs = {})
#   %cat_52 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_104, %add_102], 4), kwargs = {})
#   %view_334 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_52, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_29 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_334, 2, 0, 1), kwargs = {})
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_38, %slice_scatter_default_29), kwargs = {})
#   %view_336 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_106, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_42 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_336, 3, 1), kwargs = {})
#   %full_default_46 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 1, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_338 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_128, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_341 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_130, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_344 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_132, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_108 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_341, %view_344), kwargs = {})
#   %view_347 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_134, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_110 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_338, %view_347), kwargs = {})
#   %cat_54 : Tensor "f32[4, 8, 0, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_110, %add_108], 4), kwargs = {})
#   %view_349 : Tensor "f32[4, 8, 0, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_54, [4, 8, 0, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_33 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_46, %view_349, 2, 0, 0), kwargs = {})
#   %add_112 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_42, %slice_scatter_default_33), kwargs = {})
#   return %add_112
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_32 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_32', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_32', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_32(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 512)
    x1 = xindex // 512
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x0 + 1024*x1), None)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp1 < tmp1
    tmp3 = tl.full([1], float("nan"), tl.float32)
    tmp4 = tl.full(tmp3.shape, 0.0, tmp3.dtype)
    tmp5 = tl.where(tmp2, tmp3, tmp4)
    tmp6 = tl.full([1], 0.0, tl.float32)
    tmp7 = tl.where(tmp2, tmp5, tmp6)
    tmp8 = tmp0 + tmp7
    tl.store(out_ptr0 + (x2), tmp8, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/pb/cpbohxdtvrbu37wjhlnkbkbnwfandkdu57fnpcyqy3o4ltqe5ke5.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, neg_27], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.neg]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_102 => add_102
#   add_104 => add_104
#   add_106 => add_106
#   add_108 => add_108
#   add_110 => add_110
#   add_112 => add_112
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   cat_52 => cat_52
#   cat_54 => cat_54
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   full_default_46 => full_default_46
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   neg_27 => neg_27
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_38 => select_38
#   select_42 => select_42
#   select_45 => select_45
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   view_323 => view_323
#   view_326 => view_326
#   view_329 => view_329
#   view_332 => view_332
#   view_334 => view_334
#   view_336 => view_336
#   view_338 => view_338
#   view_341 => view_341
#   view_344 => view_344
#   view_347 => view_347
#   view_349 => view_349
#   where_12 => where_12
# Graph fragment:
#   %add_112 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_112]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_38 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 1), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_323 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_120, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_326 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_122, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_329 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_124, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_102 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_326, %view_329), kwargs = {})
#   %view_332 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_126, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_104 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_323, %view_332), kwargs = {})
#   %cat_52 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_104, %add_102], 4), kwargs = {})
#   %view_334 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_52, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_29 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_334, 2, 0, 1), kwargs = {})
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_38, %slice_scatter_default_29), kwargs = {})
#   %view_336 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_106, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_42 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_336, 3, 1), kwargs = {})
#   %full_default_46 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 1, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_338 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_128, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_341 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_130, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_344 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_132, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_108 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_341, %view_344), kwargs = {})
#   %view_347 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_134, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_110 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_338, %view_347), kwargs = {})
#   %cat_54 : Tensor "f32[4, 8, 0, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_110, %add_108], 4), kwargs = {})
#   %view_349 : Tensor "f32[4, 8, 0, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_54, [4, 8, 0, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_33 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_46, %view_349, 2, 0, 0), kwargs = {})
#   %add_112 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_42, %slice_scatter_default_33), kwargs = {})
#   %select_45 : Tensor "f32[4, 8, 1, 64, 2, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_112, -3, 0), kwargs = {})
#   %neg_27 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_45,), kwargs = {})
#   return %neg_27
triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_33 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_33', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_33', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_33(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/gf/cgf4wfienq7ancqysdwgtqxwbwpfsfxcqbuh4kmzljbckcfvpiq5.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_41, full_default_46, view_339, view_342, view_345, add_109, view_348, add_111, cat_55, view_350, add_113, view_352, view_353, view_355, view_356, view_358, add_114, view_359, add_115, view_361, add_116, view_362, add_117, cat_56, view_363, cat_57, view_364, add_118, add_119], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_102 => add_102
#   add_104 => add_104
#   add_106 => add_106
#   add_109 => add_109
#   add_111 => add_111
#   add_113 => add_113
#   add_114 => add_114
#   add_115 => add_115
#   add_116 => add_116
#   add_117 => add_117
#   add_118 => add_118
#   add_119 => add_119
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   cat_52 => cat_52
#   cat_55 => cat_55
#   cat_56 => cat_56
#   cat_57 => cat_57
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   full_default_46 => full_default_46
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_38 => select_38
#   select_41 => select_41
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   view_323 => view_323
#   view_326 => view_326
#   view_329 => view_329
#   view_332 => view_332
#   view_334 => view_334
#   view_336 => view_336
#   view_339 => view_339
#   view_342 => view_342
#   view_345 => view_345
#   view_348 => view_348
#   view_350 => view_350
#   view_352 => view_352
#   view_353 => view_353
#   view_355 => view_355
#   view_356 => view_356
#   view_358 => view_358
#   view_359 => view_359
#   view_361 => view_361
#   view_362 => view_362
#   view_363 => view_363
#   view_364 => view_364
#   where_12 => where_12
# Graph fragment:
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_106]
#   %bmm_136 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_136]
#   %bmm_142 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_142]
#   %bmm_138 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_138]
#   %bmm_140 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_140]
#   %add_118 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_118]
#   %bmm_139 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_139]
#   %bmm_143 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_143]
#   %bmm_137 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_137]
#   %bmm_141 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_141]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_38 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 1), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_323 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_120, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_326 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_122, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_329 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_124, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_102 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_326, %view_329), kwargs = {})
#   %view_332 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_126, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_104 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_323, %view_332), kwargs = {})
#   %cat_52 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_104, %add_102], 4), kwargs = {})
#   %view_334 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_52, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_29 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_334, 2, 0, 1), kwargs = {})
#   %add_106 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_38, %slice_scatter_default_29), kwargs = {})
#   %view_336 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_106, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_41 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_336, 3, 0), kwargs = {})
#   %full_default_46 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 1, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_31 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_46, %select_41, 2, 0, 1), kwargs = {})
#   %slice_scatter_default_32 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %slice_scatter_default_31, 2, 0, 1), kwargs = {})
#   %view_339 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_129, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_342 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_131, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %view_345 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_133, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_109 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_339, %view_345), kwargs = {})
#   %view_348 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_135, [4, 8, 0, 64, 2, 2]), kwargs = {})
#   %add_111 : Tensor "f32[4, 8, 0, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_342, %view_348), kwargs = {})
#   %cat_55 : Tensor "f32[4, 8, 0, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_111, %add_109], 4), kwargs = {})
#   %view_350 : Tensor "f32[4, 8, 0, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_55, [4, 8, 0, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_34 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_350, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %add_113 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_32, %slice_scatter_default_34), kwargs = {})
#   %view_352 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_136, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_353 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_137, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_355 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_138, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_356 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_139, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_358 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_140, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_114 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_355, %view_358), kwargs = {})
#   %view_359 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_141, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_115 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_353, %view_359), kwargs = {})
#   %view_361 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_142, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_116 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_352, %view_361), kwargs = {})
#   %view_362 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_143, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_117 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_356, %view_362), kwargs = {})
#   %cat_56 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_116, %add_114], 4), kwargs = {})
#   %view_363 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_56, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %cat_57 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_117, %add_115], 4), kwargs = {})
#   %view_364 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_57, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_35 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_363, 2, 0, 1, 2), kwargs = {})
#   %add_118 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_113, %slice_scatter_default_35), kwargs = {})
#   %slice_scatter_default_36 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %view_364, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %add_119 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_118, %slice_scatter_default_36), kwargs = {})
#   return %add_118,%add_119
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 9, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 589824}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 2)
    x5 = xindex // 1024
    x6 = (xindex % 512)
    x8 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x9 = xindex
    tmp0 = (x4).to(tl.int64)
    tmp1 = (tmp0).to(tl.int64)
    tmp2 = tl.full([1], 1, tl.int64)
    tmp3 = tmp1 < tmp2
    tmp4 = tl.load(in_ptr0 + (x6 + 1024*x5), tmp3, eviction_policy='evict_last', other=0.0)
    tmp5 = tl.full([1], 0.0, tl.float32)
    tmp6 = tl.where(tmp3, tmp4, tmp5)
    tmp7 = tl.full([1], 2, tl.int64)
    tmp8 = tmp1 >= tmp7
    tmp9 = tl.full([1], 0, tl.int64)
    tmp10 = tmp1 == tmp9
    tmp11 = tmp8 & tmp10
    tmp12 = tl.full([1], float("nan"), tl.float32)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp11, tmp12, tmp13)
    tmp15 = tl.where(tmp11, tmp14, tmp5)
    tmp16 = tmp6 + tmp15
    tmp17 = tmp3 & tmp10
    tmp18 = (x8).to(tl.int32)
    tmp19 = tl.full([1], 0, tl.int64)
    tmp20 = tmp18 >= tmp19
    tmp21 = (x8).to(tl.int64)
    tmp22 = (tmp21).to(tl.int64)
    tmp23 = tl.full([1], 2, tl.int64)
    tmp24 = tmp22 < tmp23
    tmp25 = tmp24 & tmp17
    tmp26 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp25, eviction_policy='evict_last', other=0.0)
    tmp27 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp25, eviction_policy='evict_last', other=0.0)
    tmp28 = tmp26 + tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp25, tmp28, tmp29)
    tmp31 = tmp18 >= tmp23
    tmp32 = tl.full([1], 4, tl.int64)
    tmp33 = tmp18 < tmp32
    tmp34 = tmp31 & tmp17
    tmp35 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp34, eviction_policy='evict_last', other=0.0)
    tmp36 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp34, eviction_policy='evict_last', other=0.0)
    tmp37 = tmp35 + tmp36
    tmp38 = tl.full(tmp37.shape, 0.0, tmp37.dtype)
    tmp39 = tl.where(tmp34, tmp37, tmp38)
    tmp40 = tl.where(tmp24, tmp30, tmp39)
    tmp41 = tl.full(tmp40.shape, 0.0, tmp40.dtype)
    tmp42 = tl.where(tmp17, tmp40, tmp41)
    tmp43 = tl.where(tmp17, tmp42, tmp5)
    tmp44 = tmp16 + tmp43
    tmp45 = tmp1 >= tmp2
    tmp46 = ((((-1) + x4) % 2)).to(tl.int64)
    tmp47 = (tmp46).to(tl.int64)
    tmp48 = tmp47 == tmp9
    tmp49 = tmp45 & tmp48
    tmp50 = (x8).to(tl.int32)
    tmp51 = tl.full([1], 0, tl.int64)
    tmp52 = tmp50 >= tmp51
    tmp53 = (x8).to(tl.int64)
    tmp54 = (tmp53).to(tl.int64)
    tmp55 = tl.full([1], 2, tl.int64)
    tmp56 = tmp54 < tmp55
    tmp57 = tmp56 & tmp49
    tmp58 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp57, eviction_policy='evict_last', other=0.0)
    tmp59 = tl.load(in_ptr6 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp57, eviction_policy='evict_last', other=0.0)
    tmp60 = tmp58 + tmp59
    tmp61 = tl.full(tmp60.shape, 0.0, tmp60.dtype)
    tmp62 = tl.where(tmp57, tmp60, tmp61)
    tmp63 = tmp50 >= tmp55
    tmp64 = tl.full([1], 4, tl.int64)
    tmp65 = tmp50 < tmp64
    tmp66 = tmp63 & tmp49
    tmp67 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp66, eviction_policy='evict_last', other=0.0)
    tmp68 = tl.load(in_ptr8 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp66, eviction_policy='evict_last', other=0.0)
    tmp69 = tmp67 + tmp68
    tmp70 = tl.full(tmp69.shape, 0.0, tmp69.dtype)
    tmp71 = tl.where(tmp66, tmp69, tmp70)
    tmp72 = tl.where(tmp56, tmp62, tmp71)
    tmp73 = tl.full(tmp72.shape, 0.0, tmp72.dtype)
    tmp74 = tl.where(tmp49, tmp72, tmp73)
    tmp75 = tl.where(tmp49, tmp74, tmp5)
    tmp76 = tmp44 + tmp75
    tl.store(in_out_ptr0 + (x9), tmp76, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ek/cekqylqkkxhtvgzoto6762mt4bmoqgggo2mc3xbl4oajcqxdszoe.py
# Topologically Sorted Source Nodes: [select_47, neg_28], Original ATen: [aten.select, aten.neg]
# Source node to ATen node mapping:
#   neg_28 => neg_28
#   select_47 => select_47
# Graph fragment:
#   %add_119 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_119]
#   %select_47 : Tensor "f32[4, 8, 2, 64, 2, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_119, -3, 0), kwargs = {})
#   %neg_28 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_47,), kwargs = {})
#   return %neg_28
triton_poi_fused_neg_select_35 = async_compile.triton('triton_poi_fused_neg_select_35', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_neg_select_35', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_neg_select_35(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/np/cnp7fxrazom3v32m2y5syy3la7vbzkzjupttsavkir6k3exzz55k.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_56, view_324, view_327, view_330, add_103, view_333, add_105, cat_53, view_335, add_107, view_366, view_367, view_369, view_370, view_372, add_120, view_373, add_121, view_375, add_122, view_376, add_123, cat_58, view_377, cat_59, view_378, add_124, add_125], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
# Source node to ATen node mapping:
#   add_100 => add_100
#   add_103 => add_103
#   add_105 => add_105
#   add_107 => add_107
#   add_120 => add_120
#   add_121 => add_121
#   add_122 => add_122
#   add_123 => add_123
#   add_124 => add_124
#   add_125 => add_125
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_96 => add_96
#   add_98 => add_98
#   cat_48 => cat_48
#   cat_50 => cat_50
#   cat_53 => cat_53
#   cat_58 => cat_58
#   cat_59 => cat_59
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   full_default_42 => full_default_42
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_34 => select_34
#   select_37 => select_37
#   slice_56 => slice_56
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_308 => view_308
#   view_311 => view_311
#   view_314 => view_314
#   view_317 => view_317
#   view_319 => view_319
#   view_321 => view_321
#   view_324 => view_324
#   view_327 => view_327
#   view_330 => view_330
#   view_333 => view_333
#   view_335 => view_335
#   view_366 => view_366
#   view_367 => view_367
#   view_369 => view_369
#   view_370 => view_370
#   view_372 => view_372
#   view_373 => view_373
#   view_375 => view_375
#   view_376 => view_376
#   view_377 => view_377
#   view_378 => view_378
#   where_12 => where_12
# Graph fragment:
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_100]
#   %bmm_123 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_123]
#   %bmm_127 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_127]
#   %bmm_121 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_121]
#   %bmm_125 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_125]
#   %add_107 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_107]
#   %bmm_144 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_144]
#   %bmm_150 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_150]
#   %bmm_146 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_146]
#   %bmm_148 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_148]
#   %bmm_147 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_147]
#   %bmm_151 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_151]
#   %bmm_145 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_145]
#   %bmm_149 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_149]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_34 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 1), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_308 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_112, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_311 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_114, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_314 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_116, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_96 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_311, %view_314), kwargs = {})
#   %view_317 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_118, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_98 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_308, %view_317), kwargs = {})
#   %cat_50 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_98, %add_96], 4), kwargs = {})
#   %view_319 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_50, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_25 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_319, 2, 0, 3), kwargs = {})
#   %add_100 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_34, %slice_scatter_default_25), kwargs = {})
#   %view_321 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_100, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_37 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_321, 3, 0), kwargs = {})
#   %full_default_42 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 2, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_27 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_42, %select_37, 2, 0, 2), kwargs = {})
#   %slice_56 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_27, 2, 0, 1), kwargs = {})
#   %slice_scatter_default_28 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %slice_56, 2, 0, 1), kwargs = {})
#   %view_324 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_121, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_327 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_123, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_330 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_125, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_103 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_324, %view_330), kwargs = {})
#   %view_333 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_127, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_105 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_327, %view_333), kwargs = {})
#   %cat_53 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_105, %add_103], 4), kwargs = {})
#   %view_335 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_53, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_30 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_335, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %add_107 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_28, %slice_scatter_default_30), kwargs = {})
#   %view_366 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_144, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_367 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_145, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_369 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_146, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_370 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_147, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_372 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_148, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_120 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_369, %view_372), kwargs = {})
#   %view_373 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_149, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_121 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_367, %view_373), kwargs = {})
#   %view_375 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_150, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_122 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_366, %view_375), kwargs = {})
#   %view_376 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_151, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_123 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_370, %view_376), kwargs = {})
#   %cat_58 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_122, %add_120], 4), kwargs = {})
#   %view_377 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_58, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %cat_59 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_123, %add_121], 4), kwargs = {})
#   %view_378 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_59, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_37 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_377, 2, 0, 3, 2), kwargs = {})
#   %add_124 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_107, %slice_scatter_default_37), kwargs = {})
#   %slice_scatter_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %view_378, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %add_125 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_124, %slice_scatter_default_38), kwargs = {})
#   return %add_107,%add_125
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_36 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_36', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/bw/cbwrkist2dqkn2ft5s7jquul3dhbt35eufd4oxdrk3iw2mhxk2cx.py
# Topologically Sorted Source Nodes: [select_49, neg_29], Original ATen: [aten.select, aten.neg]
# Source node to ATen node mapping:
#   neg_29 => neg_29
#   select_49 => select_49
# Graph fragment:
#   %add_125 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_125]
#   %select_49 : Tensor "f32[4, 8, 4, 64, 2, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_125, -3, 0), kwargs = {})
#   %neg_29 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_49,), kwargs = {})
#   return %neg_29
triton_poi_fused_neg_select_37 = async_compile.triton('triton_poi_fused_neg_select_37', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_neg_select_37', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_neg_select_37(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/4h/c4hfrwbso4rhmex2svvgb6niujjyo5fmzwzdvsesvnaweea6ky7d.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_54, view_309, view_312, view_315, add_97, view_318, add_99, cat_51, view_320, add_101, view_380, view_381, view_383, view_384, view_386, add_126, view_387, add_127, view_389, add_128, view_390, add_129, cat_60, view_391, cat_61, view_392, add_130, add_131], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
# Source node to ATen node mapping:
#   add_101 => add_101
#   add_126 => add_126
#   add_127 => add_127
#   add_128 => add_128
#   add_129 => add_129
#   add_130 => add_130
#   add_131 => add_131
#   add_88 => add_88
#   add_89 => add_89
#   add_90 => add_90
#   add_92 => add_92
#   add_94 => add_94
#   add_97 => add_97
#   add_99 => add_99
#   cat_48 => cat_48
#   cat_51 => cat_51
#   cat_60 => cat_60
#   cat_61 => cat_61
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   full_default_38 => full_default_38
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_30 => select_30
#   select_33 => select_33
#   slice_54 => slice_54
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_293 => view_293
#   view_296 => view_296
#   view_299 => view_299
#   view_302 => view_302
#   view_304 => view_304
#   view_306 => view_306
#   view_309 => view_309
#   view_312 => view_312
#   view_315 => view_315
#   view_318 => view_318
#   view_320 => view_320
#   view_380 => view_380
#   view_381 => view_381
#   view_383 => view_383
#   view_384 => view_384
#   view_386 => view_386
#   view_387 => view_387
#   view_389 => view_389
#   view_390 => view_390
#   view_391 => view_391
#   view_392 => view_392
#   where_12 => where_12
# Graph fragment:
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_94]
#   %bmm_115 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_115]
#   %bmm_119 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_119]
#   %bmm_113 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_113]
#   %bmm_117 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_117]
#   %add_101 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_101]
#   %bmm_152 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_152]
#   %bmm_158 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_158]
#   %bmm_154 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_154]
#   %bmm_156 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_156]
#   %bmm_155 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_155]
#   %bmm_159 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_159]
#   %bmm_153 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_153]
#   %bmm_157 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_157]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_30 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 1), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_293 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_104, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_296 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_106, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_299 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_108, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_90 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_296, %view_299), kwargs = {})
#   %view_302 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_110, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_92 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_293, %view_302), kwargs = {})
#   %cat_48 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_92, %add_90], 4), kwargs = {})
#   %view_304 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_48, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_21 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_304, 2, 0, 7), kwargs = {})
#   %add_94 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_30, %slice_scatter_default_21), kwargs = {})
#   %view_306 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_94, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_33 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_306, 3, 0), kwargs = {})
#   %full_default_38 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 4, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_23 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_38, %select_33, 2, 0, 4), kwargs = {})
#   %slice_54 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_23, 2, 0, 1), kwargs = {})
#   %slice_scatter_default_24 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %slice_54, 2, 0, 1), kwargs = {})
#   %view_309 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_113, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_312 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_115, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_315 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_117, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_97 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_309, %view_315), kwargs = {})
#   %view_318 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_119, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_99 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_312, %view_318), kwargs = {})
#   %cat_51 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_99, %add_97], 4), kwargs = {})
#   %view_320 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_51, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_26 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_320, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %add_101 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_24, %slice_scatter_default_26), kwargs = {})
#   %view_380 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_152, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_381 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_153, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_383 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_154, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_384 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_155, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_386 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_156, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_126 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_383, %view_386), kwargs = {})
#   %view_387 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_157, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_127 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_381, %view_387), kwargs = {})
#   %view_389 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_158, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_128 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_380, %view_389), kwargs = {})
#   %view_390 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_159, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_129 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_384, %view_390), kwargs = {})
#   %cat_60 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_128, %add_126], 4), kwargs = {})
#   %view_391 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_60, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %cat_61 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_129, %add_127], 4), kwargs = {})
#   %view_392 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_61, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_39 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_391, 2, 0, 7, 2), kwargs = {})
#   %add_130 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_101, %slice_scatter_default_39), kwargs = {})
#   %slice_scatter_default_40 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %view_392, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %add_131 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_130, %slice_scatter_default_40), kwargs = {})
#   return %add_101,%add_131
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_38 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_38', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_38', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 13, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 3014656}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_38(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 8)
    x5 = xindex // 4096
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
    tmp4 = tl.load(in_ptr0 + (x6 + 1024*x4 + 4096*x5), tmp3, other=0.0)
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
    tmp22 = tl.load(in_ptr1 + ((-256) + x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 768*x5), tmp21, other=0.0)
    tmp23 = tl.load(in_ptr2 + ((-256) + x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 768*x5), tmp21, other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tmp14 >= tmp19
    tmp28 = tl.full([1], 4, tl.int64)
    tmp29 = tmp14 < tmp28
    tmp30 = tmp27 & tmp13
    tmp31 = tl.load(in_ptr3 + ((-256) + x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 768*x5), tmp30, other=0.0)
    tmp32 = tl.load(in_ptr4 + ((-256) + x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 768*x5), tmp30, other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tl.where(tmp20, tmp26, tmp35)
    tmp37 = tl.full(tmp36.shape, 0.0, tmp36.dtype)
    tmp38 = tl.where(tmp13, tmp36, tmp37)
    tmp39 = tl.where(tmp13, tmp38, tmp5)
    tmp40 = tmp6 + tmp39
    tmp41 = tl.full([1], 7, tl.int64)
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
    tmp52 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1024*x5), tmp51, other=0.0)
    tmp53 = tl.load(in_ptr6 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1024*x5), tmp51, other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tmp44 >= tmp49
    tmp58 = tl.full([1], 4, tl.int64)
    tmp59 = tmp44 < tmp58
    tmp60 = tmp57 & tmp43
    tmp61 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1024*x5), tmp60, other=0.0)
    tmp62 = tl.load(in_ptr8 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1024*x5), tmp60, other=0.0)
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
    tmp84 = tl.load(in_ptr9 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 1024*x5), tmp83, other=0.0)
    tmp85 = tl.load(in_ptr10 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 1024*x5), tmp83, other=0.0)
    tmp86 = tmp84 + tmp85
    tmp87 = tl.full(tmp86.shape, 0.0, tmp86.dtype)
    tmp88 = tl.where(tmp83, tmp86, tmp87)
    tmp89 = tmp76 >= tmp81
    tmp90 = tl.full([1], 4, tl.int64)
    tmp91 = tmp76 < tmp90
    tmp92 = tmp89 & tmp75
    tmp93 = tl.load(in_ptr11 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 1024*x5), tmp92, other=0.0)
    tmp94 = tl.load(in_ptr12 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 1024*x5), tmp92, other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tl.where(tmp82, tmp88, tmp97)
    tmp99 = tl.full(tmp98.shape, 0.0, tmp98.dtype)
    tmp100 = tl.where(tmp75, tmp98, tmp99)
    tmp101 = tl.where(tmp75, tmp100, tmp5)
    tmp102 = tmp70 + tmp101
    tl.store(in_out_ptr0 + (x7), tmp102, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/lo/clocsnjrgoukdjgwzvec7o7oi7s7wdxioaotyl2k2tw3jxyj4y33.py
# Topologically Sorted Source Nodes: [select_51, neg_30], Original ATen: [aten.select, aten.neg]
# Source node to ATen node mapping:
#   neg_30 => neg_30
#   select_51 => select_51
# Graph fragment:
#   %add_131 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_131]
#   %select_51 : Tensor "f32[4, 8, 8, 64, 2, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.select.int](args = (%add_131, -3, 0), kwargs = {})
#   %neg_30 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%select_51,), kwargs = {})
#   return %neg_30
triton_poi_fused_neg_select_39 = async_compile.triton('triton_poi_fused_neg_select_39', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_neg_select_39', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_neg_select_39(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = xindex // 4
    x2 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1), None)
    tmp1 = -tmp0
    tl.store(out_ptr0 + (x2), tmp1, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/2a/c2a7iweihbte75decyp75z5kokqnfifif5wtrxapbdlgwgefrjmc.py
# Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_52, view_294, view_297, view_300, add_91, view_303, add_93, cat_49, view_305, add_95, view_394, view_395, view_397, view_398, view_400, add_132, view_401, add_133, view_403, add_134, view_404, add_135, cat_62, view_405, cat_63, view_406, add_136, add_137], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
# Source node to ATen node mapping:
#   add_132 => add_132
#   add_133 => add_133
#   add_134 => add_134
#   add_135 => add_135
#   add_136 => add_136
#   add_137 => add_137
#   add_88 => add_88
#   add_89 => add_89
#   add_91 => add_91
#   add_93 => add_93
#   add_95 => add_95
#   cat_49 => cat_49
#   cat_62 => cat_62
#   cat_63 => cat_63
#   clamp_min => clamp_min
#   div_55 => div_55
#   div_56 => div_56
#   expand_124 => expand_124
#   full_default_2 => full_default_2
#   full_default_33 => full_default_33
#   full_default_34 => full_default_34
#   gt_9 => gt_9
#   mul_92 => mul_92
#   mul_93 => mul_93
#   mul_94 => mul_94
#   pow_26 => pow_26
#   select_29 => select_29
#   slice_52 => slice_52
#   sqrt => sqrt
#   view_202 => view_202
#   view_291 => view_291
#   view_294 => view_294
#   view_297 => view_297
#   view_300 => view_300
#   view_303 => view_303
#   view_305 => view_305
#   view_394 => view_394
#   view_395 => view_395
#   view_397 => view_397
#   view_398 => view_398
#   view_400 => view_400
#   view_401 => view_401
#   view_403 => view_403
#   view_404 => view_404
#   view_405 => view_405
#   view_406 => view_406
#   where_12 => where_12
# Graph fragment:
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_89]
#   %bmm_107 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_107]
#   %bmm_111 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_111]
#   %bmm_105 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_105]
#   %bmm_109 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_109]
#   %add_95 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_95]
#   %bmm_160 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_160]
#   %bmm_166 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_166]
#   %bmm_162 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_162]
#   %bmm_164 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_164]
#   %bmm_163 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_163]
#   %bmm_167 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_167]
#   %bmm_161 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_161]
#   %bmm_165 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_165]
#   %full_default_2 : Tensor "f32[][]cuda:0"[num_users=11] = call_function[target=torch.ops.aten.full.default](args = ([], 0.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %view_202 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_33, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div_55 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%add_87, %sqrt), kwargs = {})
#   %mul_92 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%sqrt, 2), kwargs = {})
#   %div_56 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sum_30, %mul_92), kwargs = {})
#   %gt_9 : Tensor "b8[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.gt.Scalar](args = (%sum_1, 1e-38), kwargs = {})
#   %where_12 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt_9, %div_56, %full_default_2), kwargs = {})
#   %expand_124 : Tensor "f32[4, 8, 64, 2, 2, 2][512, 64, 1, 0, 0, 0]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.expand.default](args = (%where_12, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %pow_26 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 1.0), kwargs = {})
#   %mul_93 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Scalar](args = (%pow_26, 2.0), kwargs = {})
#   %mul_94 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%expand_124, %mul_93), kwargs = {})
#   %add_88 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%div_55, %mul_94), kwargs = {})
#   %full_default_33 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 16, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_33, %add_88, 2, -1), kwargs = {})
#   %add_89 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_202, %select_scatter_default_1), kwargs = {})
#   %view_291 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_89, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %select_29 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_291, 3, 0), kwargs = {})
#   %full_default_34 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=6] = call_function[target=torch.ops.aten.full.default](args = ([4, 8, 8, 64, 2, 2, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %slice_scatter_default_19 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_34, %select_29, 2, 0, 8), kwargs = {})
#   %slice_52 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%slice_scatter_default_19, 2, 0, 1), kwargs = {})
#   %slice_scatter_default_20 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_33, %slice_52, 2, 0, 1), kwargs = {})
#   %view_294 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_105, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_297 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_107, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_300 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_109, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_91 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_294, %view_300), kwargs = {})
#   %view_303 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_111, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_93 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_297, %view_303), kwargs = {})
#   %cat_49 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_93, %add_91], 4), kwargs = {})
#   %view_305 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_49, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_22 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_33, %view_305, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %add_95 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%slice_scatter_default_20, %slice_scatter_default_22), kwargs = {})
#   %view_394 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_160, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_395 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_161, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_397 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_162, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_398 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_163, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_400 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_164, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_132 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_397, %view_400), kwargs = {})
#   %view_401 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_165, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_133 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_395, %view_401), kwargs = {})
#   %view_403 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_166, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_134 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_394, %view_403), kwargs = {})
#   %view_404 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_167, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_135 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_398, %view_404), kwargs = {})
#   %cat_62 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_134, %add_132], 4), kwargs = {})
#   %view_405 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_62, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %cat_63 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%add_135, %add_133], 4), kwargs = {})
#   %view_406 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_63, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_scatter_default_41 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_33, %view_405, 2, 0, 15, 2), kwargs = {})
#   %add_136 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_95, %slice_scatter_default_41), kwargs = {})
#   %slice_scatter_default_42 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice_scatter.default](args = (%full_default_33, %view_406, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %add_137 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_136, %slice_scatter_default_42), kwargs = {})
#   return %add_95,%add_137
triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_40 = async_compile.triton('triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_40', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 262144}, 
    filename=__file__,
    triton_meta={'signature': {'in_out_ptr0': '*fp32', 'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'in_ptr8': '*fp32', 'in_ptr9': '*fp32', 'in_ptr10': '*fp32', 'in_ptr11': '*fp32', 'in_ptr12': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]], (10,): [['tt.divisibility', 16]], (11,): [['tt.divisibility', 16]], (12,): [['tt.divisibility', 16]], (13,): [['tt.divisibility', 16]], (14,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_40', 'mutated_arg_names': ['in_out_ptr0'], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 13, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 6160384}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_40(in_out_ptr0, in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, in_ptr8, in_ptr9, in_ptr10, in_ptr11, in_ptr12, xnumel, XBLOCK : tl.constexpr):
    xnumel = 262144
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 16)
    x5 = xindex // 8192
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
    tmp4 = tl.load(in_ptr0 + (x6 + 1024*x4 + 8192*x5), tmp3, other=0.0)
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
    tmp22 = tl.load(in_ptr1 + ((-256) + x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1792*x5), tmp21, other=0.0)
    tmp23 = tl.load(in_ptr2 + ((-256) + x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1792*x5), tmp21, other=0.0)
    tmp24 = tmp22 + tmp23
    tmp25 = tl.full(tmp24.shape, 0.0, tmp24.dtype)
    tmp26 = tl.where(tmp21, tmp24, tmp25)
    tmp27 = tmp14 >= tmp19
    tmp28 = tl.full([1], 4, tl.int64)
    tmp29 = tmp14 < tmp28
    tmp30 = tmp27 & tmp13
    tmp31 = tl.load(in_ptr3 + ((-256) + x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1792*x5), tmp30, other=0.0)
    tmp32 = tl.load(in_ptr4 + ((-256) + x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 1792*x5), tmp30, other=0.0)
    tmp33 = tmp31 + tmp32
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp30, tmp33, tmp34)
    tmp36 = tl.where(tmp20, tmp26, tmp35)
    tmp37 = tl.full(tmp36.shape, 0.0, tmp36.dtype)
    tmp38 = tl.where(tmp13, tmp36, tmp37)
    tmp39 = tl.where(tmp13, tmp38, tmp5)
    tmp40 = tmp6 + tmp39
    tmp41 = tl.full([1], 15, tl.int64)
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
    tmp52 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 2048*x5), tmp51, other=0.0)
    tmp53 = tl.load(in_ptr6 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 2048*x5), tmp51, other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tmp44 >= tmp49
    tmp58 = tl.full([1], 4, tl.int64)
    tmp59 = tmp44 < tmp58
    tmp60 = tmp57 & tmp43
    tmp61 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 2048*x5), tmp60, other=0.0)
    tmp62 = tl.load(in_ptr8 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4 // 2) + 2048*x5), tmp60, other=0.0)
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
    tmp84 = tl.load(in_ptr9 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 2048*x5), tmp83, other=0.0)
    tmp85 = tl.load(in_ptr10 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 2048*x5), tmp83, other=0.0)
    tmp86 = tmp84 + tmp85
    tmp87 = tl.full(tmp86.shape, 0.0, tmp86.dtype)
    tmp88 = tl.where(tmp83, tmp86, tmp87)
    tmp89 = tmp76 >= tmp81
    tmp90 = tl.full([1], 4, tl.int64)
    tmp91 = tmp76 < tmp90
    tmp92 = tmp89 & tmp75
    tmp93 = tl.load(in_ptr11 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 2048*x5), tmp92, other=0.0)
    tmp94 = tl.load(in_ptr12 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(triton_helpers.div_floor_integer((-1) + x4,  2)) + 2048*x5), tmp92, other=0.0)
    tmp95 = tmp93 + tmp94
    tmp96 = tl.full(tmp95.shape, 0.0, tmp95.dtype)
    tmp97 = tl.where(tmp92, tmp95, tmp96)
    tmp98 = tl.where(tmp82, tmp88, tmp97)
    tmp99 = tl.full(tmp98.shape, 0.0, tmp98.dtype)
    tmp100 = tl.where(tmp75, tmp98, tmp99)
    tmp101 = tl.where(tmp75, tmp100, tmp5)
    tmp102 = tmp70 + tmp101
    tl.store(in_out_ptr0 + (x7), tmp102, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/im/cimtrfwwgpnntvgt2t22jyxmzvaetlktvgoqouxmtf7pjfc5hnwr.py
# Topologically Sorted Source Nodes: [view_407, select_53, select_54, neg_31, unsqueeze, unsqueeze_2, unsqueeze_5, mul_2, unsqueeze_7, mul_3, cross, mul_96, sum_31, unsqueeze_1, mul, unsqueeze_3, mul_1, outer, mul_98, sum_32, neg_32, neg_33, mul_100, sum_33, mul_102, sum_34], Original ATen: [aten.view, aten.select, aten.neg, aten.unsqueeze, aten.mul, aten.sub, aten.sum, aten.add]
# Source node to ATen node mapping:
#   cross => sub
#   mul => mul
#   mul_1 => mul_1
#   mul_100 => mul_100
#   mul_102 => mul_102
#   mul_2 => mul_2
#   mul_3 => mul_3
#   mul_96 => mul_96
#   mul_98 => mul_98
#   neg_31 => neg_31
#   neg_32 => neg_32
#   neg_33 => neg_33
#   outer => add
#   select_53 => select_53
#   select_54 => select_54
#   sum_31 => sum_31
#   sum_32 => sum_32
#   sum_33 => sum_33
#   sum_34 => sum_34
#   unsqueeze => unsqueeze
#   unsqueeze_1 => unsqueeze_1
#   unsqueeze_2 => unsqueeze_2
#   unsqueeze_3 => unsqueeze_3
#   unsqueeze_5 => unsqueeze_5
#   unsqueeze_7 => unsqueeze_7
#   view_407 => view_407
# Graph fragment:
#   %add_137 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_137]
#   %getitem_1 : Tensor "f32[4, 128, 64, 2][32768, 256, 4, 2]cuda:0" = PlaceHolder[target=getitem_1]
#   %getitem : Tensor "f32[4, 128, 64, 2][32768, 256, 4, 2]cuda:0" = PlaceHolder[target=getitem]
#   %view_407 : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_137, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %select_53 : Tensor "f32[4, 128, 64, 2, 2][65536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_407, -3, 0), kwargs = {})
#   %select_54 : Tensor "f32[4, 128, 64, 2, 2][65536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_407, -3, 1), kwargs = {})
#   %neg_31 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.neg.default](args = (%select_54,), kwargs = {})
#   %unsqueeze : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -1), kwargs = {})
#   %unsqueeze_2 : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -1), kwargs = {})
#   %unsqueeze_5 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %mul_2 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_2, %unsqueeze_5), kwargs = {})
#   %unsqueeze_7 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %mul_3 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze, %unsqueeze_7), kwargs = {})
#   %sub : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_2, %mul_3), kwargs = {})
#   %mul_96 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_31, %sub), kwargs = {})
#   %sum_31 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_96, [3, 4], True), kwargs = {})
#   %unsqueeze_1 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %mul : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze, %unsqueeze_1), kwargs = {})
#   %unsqueeze_3 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %mul_1 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_2, %unsqueeze_3), kwargs = {})
#   %add : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul, %mul_1), kwargs = {})
#   %mul_98 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_31, %add), kwargs = {})
#   %sum_32 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_98, [3, 4], True), kwargs = {})
#   %neg_32 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.neg.default](args = (%select_53,), kwargs = {})
#   %neg_33 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%neg_32,), kwargs = {})
#   %mul_100 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_33, %sub), kwargs = {})
#   %sum_33 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_100, [3, 4], True), kwargs = {})
#   %mul_102 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_32, %add), kwargs = {})
#   %sum_34 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_102, [3, 4], True), kwargs = {})
#   return %sum_31,%sum_32,%sum_33,%sum_34
triton_poi_fused_add_mul_neg_select_sub_sum_unsqueeze_view_41 = async_compile.triton('triton_poi_fused_add_mul_neg_select_sub_sum_unsqueeze_view_41', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/4z/c4zyp4kn4dtb65cvh2uqnunwvgbje7fycqosxntqw46qs3aqcgsm.py
# Topologically Sorted Source Nodes: [add_138, add_140, squeeze_6, squeeze_7, full_default_58, squeeze_8, squeeze_9, add_142], Original ATen: [aten.add, aten.squeeze, aten.select_backward]
# Source node to ATen node mapping:
#   add_138 => add_138
#   add_140 => add_140
#   add_142 => add_142
#   full_default_58 => full_default_58
#   squeeze_6 => squeeze_6
#   squeeze_7 => squeeze_7
#   squeeze_8 => squeeze_8
#   squeeze_9 => squeeze_9
# Graph fragment:
#   %sum_32 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 32768, 32768]cuda:0" = PlaceHolder[target=sum_32]
#   %sum_33 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 32768, 32768]cuda:0" = PlaceHolder[target=sum_33]
#   %sum_31 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 32768, 32768]cuda:0" = PlaceHolder[target=sum_31]
#   %sum_34 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 32768, 32768]cuda:0" = PlaceHolder[target=sum_34]
#   %add_138 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_32, %sum_33), kwargs = {})
#   %add_140 : Tensor "f32[4, 128, 64, 1, 1][8192, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%sum_31, %sum_34), kwargs = {})
#   %squeeze_6 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_138, 4), kwargs = {})
#   %squeeze_7 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%squeeze_6, 3), kwargs = {})
#   %full_default_58 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.full.default](args = ([4, 128, 64, 2], 0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %select_scatter_default_2 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_58, %squeeze_7, 3, 1), kwargs = {})
#   %squeeze_8 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%add_140, 4), kwargs = {})
#   %squeeze_9 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%squeeze_8, 3), kwargs = {})
#   %select_scatter_default_3 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select_scatter.default](args = (%full_default_58, %squeeze_9, 3, 0), kwargs = {})
#   %add_142 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%select_scatter_default_2, %select_scatter_default_3), kwargs = {})
#   return %add_142
triton_poi_fused_add_select_backward_squeeze_42 = async_compile.triton('triton_poi_fused_add_select_backward_squeeze_42', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_select_backward_squeeze_42', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1048576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_select_backward_squeeze_42(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 2)
    x1 = xindex // 2
    x2 = xindex
    tmp3 = tl.load(in_ptr0 + (x1), None, eviction_policy='evict_last')
    tmp4 = tl.load(in_ptr1 + (x1), None, eviction_policy='evict_last')
    tmp10 = tl.load(in_ptr2 + (x1), None, eviction_policy='evict_last')
    tmp11 = tl.load(in_ptr3 + (x1), None, eviction_policy='evict_last')
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 1, tl.int32)
    tmp2 = tmp0 == tmp1
    tmp5 = tmp3 + tmp4
    tmp6 = tl.full([1], 0.0, tl.float32)
    tmp7 = tl.where(tmp2, tmp5, tmp6)
    tmp8 = tl.full([1], 0, tl.int32)
    tmp9 = tmp0 == tmp8
    tmp12 = tmp10 + tmp11
    tmp13 = tl.where(tmp9, tmp12, tmp6)
    tmp14 = tmp7 + tmp13
    tl.store(out_ptr0 + (x2), tmp14, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/py/cpyqm5noogmsy7h7luhiwfj5fqdsicm4vbfhskqj5cqgt4apxsnw.py
# Topologically Sorted Source Nodes: [view_407, select_53, select_54, neg_31, r, mul_95, unsqueeze, unsqueeze_2, unsqueeze_5, unsqueeze_7, i, mul_97, unsqueeze_1, unsqueeze_3, neg_32, neg_33, mul_99, add_139, mul_101, add_141, neg_34, mul_103, mul_104, sum_35, sum_36, squeeze_10, squeeze_11, mul_105, mul_106, sum_37, sum_38, squeeze_12, add_143, squeeze_13, add_144, mul_107, mul_108, sum_39, sum_40, squeeze_14, add_145, squeeze_15, add_146, mul_109, mul_110, sum_41, sum_42, squeeze_16, add_147, squeeze_17, add_148], Original ATen: [aten.view, aten.select, aten.neg, aten.unsqueeze, aten.mul, aten.add, aten.sum, aten.squeeze]
# Source node to ATen node mapping:
#   add_139 => add_139
#   add_141 => add_141
#   add_143 => add_143
#   add_144 => add_144
#   add_145 => add_145
#   add_146 => add_146
#   add_147 => add_147
#   add_148 => add_148
#   i => select_1, unsqueeze_10, unsqueeze_11
#   mul_101 => mul_101
#   mul_103 => mul_103
#   mul_104 => mul_104
#   mul_105 => mul_105
#   mul_106 => mul_106
#   mul_107 => mul_107
#   mul_108 => mul_108
#   mul_109 => mul_109
#   mul_110 => mul_110
#   mul_95 => mul_95
#   mul_97 => mul_97
#   mul_99 => mul_99
#   neg_31 => neg_31
#   neg_32 => neg_32
#   neg_33 => neg_33
#   neg_34 => neg_34
#   r => select, unsqueeze_8, unsqueeze_9
#   select_53 => select_53
#   select_54 => select_54
#   squeeze_10 => squeeze_10
#   squeeze_11 => squeeze_11
#   squeeze_12 => squeeze_12
#   squeeze_13 => squeeze_13
#   squeeze_14 => squeeze_14
#   squeeze_15 => squeeze_15
#   squeeze_16 => squeeze_16
#   squeeze_17 => squeeze_17
#   sum_35 => sum_35
#   sum_36 => sum_36
#   sum_37 => sum_37
#   sum_38 => sum_38
#   sum_39 => sum_39
#   sum_40 => sum_40
#   sum_41 => sum_41
#   sum_42 => sum_42
#   unsqueeze => unsqueeze
#   unsqueeze_1 => unsqueeze_1
#   unsqueeze_2 => unsqueeze_2
#   unsqueeze_3 => unsqueeze_3
#   unsqueeze_5 => unsqueeze_5
#   unsqueeze_7 => unsqueeze_7
#   view_407 => view_407
# Graph fragment:
#   %add_137 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=add_137]
#   %primals_2 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=primals_2]
#   %getitem_1 : Tensor "f32[4, 128, 64, 2][32768, 256, 4, 2]cuda:0" = PlaceHolder[target=getitem_1]
#   %getitem : Tensor "f32[4, 128, 64, 2][32768, 256, 4, 2]cuda:0" = PlaceHolder[target=getitem]
#   %add_144 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_144]
#   %add_145 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_145]
#   %add_143 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_143]
#   %add_147 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_147]
#   %view_407 : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%add_137, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %select_53 : Tensor "f32[4, 128, 64, 2, 2][65536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_407, -3, 0), kwargs = {})
#   %select_54 : Tensor "f32[4, 128, 64, 2, 2][65536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%view_407, -3, 1), kwargs = {})
#   %neg_31 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.neg.default](args = (%select_54,), kwargs = {})
#   %select : Tensor "f32[4, 128, 64][16384, 128, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%primals_2, 3, 0), kwargs = {})
#   %unsqueeze_8 : Tensor "f32[4, 128, 64, 1][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select, 3), kwargs = {})
#   %unsqueeze_9 : Tensor "f32[4, 128, 64, 1, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%unsqueeze_8, 4), kwargs = {})
#   %mul_95 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_31, %unsqueeze_9), kwargs = {})
#   %unsqueeze : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -1), kwargs = {})
#   %unsqueeze_2 : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -1), kwargs = {})
#   %unsqueeze_5 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %unsqueeze_7 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %select_1 : Tensor "f32[4, 128, 64][16384, 128, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%primals_2, 3, 1), kwargs = {})
#   %unsqueeze_10 : Tensor "f32[4, 128, 64, 1][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_1, 3), kwargs = {})
#   %unsqueeze_11 : Tensor "f32[4, 128, 64, 1, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%unsqueeze_10, 4), kwargs = {})
#   %mul_97 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_31, %unsqueeze_11), kwargs = {})
#   %unsqueeze_1 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %unsqueeze_3 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %neg_32 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.neg.default](args = (%select_53,), kwargs = {})
#   %neg_33 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%neg_32,), kwargs = {})
#   %mul_99 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_33, %unsqueeze_11), kwargs = {})
#   %add_139 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_95, %mul_99), kwargs = {})
#   %mul_101 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_32, %unsqueeze_9), kwargs = {})
#   %add_141 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_97, %mul_101), kwargs = {})
#   %neg_34 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.neg.default](args = (%add_139,), kwargs = {})
#   %mul_103 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_34, %unsqueeze), kwargs = {})
#   %mul_104 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%neg_34, %unsqueeze_7), kwargs = {})
#   %sum_35 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_104, [4], True), kwargs = {})
#   %sum_36 : Tensor "f32[4, 128, 64, 1, 2][16384, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_103, [3], True), kwargs = {})
#   %squeeze_10 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_36, -2), kwargs = {})
#   %squeeze_11 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_35, -1), kwargs = {})
#   %mul_105 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_139, %unsqueeze_2), kwargs = {})
#   %mul_106 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_139, %unsqueeze_5), kwargs = {})
#   %sum_37 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_106, [4], True), kwargs = {})
#   %sum_38 : Tensor "f32[4, 128, 64, 1, 2][16384, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_105, [3], True), kwargs = {})
#   %squeeze_12 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_38, -2), kwargs = {})
#   %add_143 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%squeeze_11, %squeeze_12), kwargs = {})
#   %squeeze_13 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_37, -1), kwargs = {})
#   %add_144 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%squeeze_10, %squeeze_13), kwargs = {})
#   %mul_107 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_141, %unsqueeze_2), kwargs = {})
#   %mul_108 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_141, %unsqueeze_3), kwargs = {})
#   %sum_39 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_108, [4], True), kwargs = {})
#   %sum_40 : Tensor "f32[4, 128, 64, 1, 2][16384, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_107, [3], True), kwargs = {})
#   %squeeze_14 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_40, -2), kwargs = {})
#   %add_145 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_144, %squeeze_14), kwargs = {})
#   %squeeze_15 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_39, -1), kwargs = {})
#   %add_146 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_145, %squeeze_15), kwargs = {})
#   %mul_109 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_141, %unsqueeze), kwargs = {})
#   %mul_110 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_141, %unsqueeze_1), kwargs = {})
#   %sum_41 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_110, [4], True), kwargs = {})
#   %sum_42 : Tensor "f32[4, 128, 64, 1, 2][16384, 128, 2, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%mul_109, [3], True), kwargs = {})
#   %squeeze_16 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_42, -2), kwargs = {})
#   %add_147 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_143, %squeeze_16), kwargs = {})
#   %squeeze_17 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.squeeze.dim](args = (%sum_41, -1), kwargs = {})
#   %add_148 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_147, %squeeze_17), kwargs = {})
#   return %add_143,%add_144,%add_145,%add_146,%add_147,%add_148
triton_poi_fused_add_mul_neg_select_squeeze_sum_unsqueeze_view_43 = async_compile.triton('triton_poi_fused_add_mul_neg_select_squeeze_sum_unsqueeze_view_43', '''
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
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/el/celkkt4clgqly2iwwsnpumixt2lbhydr2c74rwgygfftk4u3cfmf.py
# Topologically Sorted Source Nodes: [unsqueeze_38, unsqueeze_39, cat_64], Original ATen: [aten.stack]
# Source node to ATen node mapping:
#   cat_64 => cat_64
#   unsqueeze_38 => unsqueeze_38
#   unsqueeze_39 => unsqueeze_39
# Graph fragment:
#   %add_148 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_148]
#   %add_146 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=add_146]
#   %unsqueeze_38 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_148, 4), kwargs = {})
#   %unsqueeze_39 : Tensor "f32[4, 128, 64, 2, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%add_146, 4), kwargs = {})
#   %cat_64 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_38, %unsqueeze_39], -1), kwargs = {})
#   return %cat_64
triton_poi_fused_stack_44 = async_compile.triton('triton_poi_fused_stack_44', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 131072}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_stack_44', 'mutated_arg_names': [], 'optimize_mem': True, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 2, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1572864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_stack_44(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 2)
    x1 = xindex // 2
    x2 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x1), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tmp0 >= tmp5
    tmp9 = tl.full([1], 2, tl.int64)
    tmp10 = tmp0 < tmp9
    tmp11 = tl.load(in_ptr1 + (x1), tmp8, eviction_policy='evict_last', other=0.0)
    tmp12 = tl.where(tmp6, tmp7, tmp11)
    tl.store(out_ptr0 + (x2), tmp12, None)
''', device_str='cuda')


async_compile.wait(globals())
del async_compile

class Runner:
    def __init__(self, partitions):
        self.partitions = partitions

    def recursively_apply_fns(self, fns):
        new_callables = []
        for fn, c in zip(fns, self.partitions):
            new_callables.append(fn(c))
        self.partitions = new_callables

    def call(self, args):
        primals_2, getitem, getitem_1, select_2, sum_1, cat_16, sum_2, cat_17, sum_3, cat_18, sum_4, sqrt_4, cat_21, sum_6, cat_24, sum_7, getitem_58, getitem_59, unsqueeze_14, unsqueeze_15, cat_27, getitem_62, getitem_63, unsqueeze_19, unsqueeze_20, getitem_66, getitem_67, getitem_68, getitem_69, select_3, permute, permute_1, permute_2, permute_3, permute_8, permute_9, permute_10, permute_11, div_38, mul_76, gt_5, mul_77, permute_16, permute_17, permute_18, permute_19, div_42, permute_24, permute_25, permute_26, permute_27, div_46, permute_32, permute_33, permute_34, permute_35, permute_40, permute_41, permute_42, permute_43, permute_48, permute_49, permute_50, permute_51, permute_56, permute_57, permute_58, permute_59, permute_64, permute_65, permute_66, permute_67, permute_72, permute_73, permute_74, permute_75, permute_80, permute_81, permute_82, permute_83, permute_88, permute_89, permute_90, permute_91, permute_96, permute_97, permute_98, permute_99, permute_104, permute_105, permute_106, permute_107, tangents_1, tangents_2 = args
        args.clear()
        assert_size_stride_grouped((tangents_2, select_3), ((4, 64, 2, 2), (4, 64, 2, 2)), ((256, 4, 2, 1), (32768, 4, 2, 1)), 'input')
        with torch.cuda._DeviceGuard(0):
            torch.cuda.set_device(0)
            tangents_2 = copy_if_misaligned(tangents_2)
            buf0 = empty_strided_cuda((4, 64, 1, 1), (64, 1, 256, 256), torch.float32)
            # Topologically Sorted Source Nodes: [neg_1, square_12, sum_13, clamp_min_8, sqrt_8, div_12, div_13, mul_22, sum_14], Original ATen: [aten.neg, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_div_mul_neg_pow_sqrt_sum_0.run(tangents_2, select_3, buf0, 256, stream=raw_stream0)
            buf1 = empty_strided_cuda((4, 64, 2, 2), (256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_1.run(tangents_2, select_3, buf0, buf1, 1024, stream=raw_stream0)
            del buf0
            del select_3
            del tangents_2
            assert_size_stride_grouped((getitem_66, getitem_67, getitem_68, getitem_69, tangents_1), ((4, 128, 64), (4, 128, 64), (4, 128, 64), (4, 128, 64), (4, 128, 64, 3)), ((32768, 256, 4), (32768, 256, 4), (32768, 256, 4), (32768, 256, 4), (24576, 192, 3, 1)), 'input')
            tangents_1 = copy_if_misaligned(tangents_1)
            buf3 = empty_strided_cuda((4, 128, 64), (8192, 64, 1), torch.float32)
            buf4 = empty_strided_cuda((4, 128, 64), (8192, 64, 1), torch.float32)
            buf5 = empty_strided_cuda((4, 128, 64), (8192, 64, 1), torch.float32)
            buf6 = empty_strided_cuda((4, 128, 64), (8192, 64, 1), torch.float32)
            buf7 = buf4; del buf4  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, select_4, select_5, select_6, square_8, square_9, upper, square_10, square_11, lower, norm, good, where_3, denom, sub_20, div_16, div_17, neg_2, mul_26, div_18, mul_19, mul_20, sub_19, mul_21, div_19, div_20, neg_4, mul_27, div_21, add_23, mul_28, mul_16, mul_17, add_21, mul_18, div_22, div_23, neg_6, mul_33, div_24, add_24, mul_34, where_4], Original ATen: [aten.scalar_tensor, aten.select, aten.pow, aten.add, aten.gt, aten.where, aten.sub, aten.div, aten.neg, aten.mul]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_div_gt_mul_neg_pow_scalar_tensor_select_sub_where_2.run(buf7, getitem_66, getitem_67, getitem_68, getitem_69, tangents_1, buf3, buf5, buf6, 32768, stream=raw_stream0)
            del tangents_1
            buf8 = empty_strided_cuda((4, 128, 64, 4), (32768, 256, 4, 1), torch.float32)
            # Topologically Sorted Source Nodes: [neg_3, neg_5, mul_29, mul_30, mul_31, mul_32, mul_35, mul_36, add_25, add_26, mul_37, mul_38, add_27, add_28, add_29, add_30, pow_15, mul_39, mul_40, add_31, pow_16, mul_41, mul_42, add_32, pow_17, mul_43, mul_44, add_33, pow_18, mul_45, mul_46, add_34, unsqueeze_26, unsqueeze_27, unsqueeze_28, unsqueeze_29, cat_31], Original ATen: [aten.neg, aten.mul, aten.add, aten.pow, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_mul_neg_pow_stack_3.run(buf5, getitem_69, buf6, getitem_68, buf3, buf7, getitem_66, getitem_67, buf8, 131072, stream=raw_stream0)
            del buf3
            del buf5
            del buf6
            del buf7
            del getitem_66
            del getitem_67
            del getitem_68
            del getitem_69
            assert_size_stride_grouped((getitem_63, getitem_62), ((4, 8, 16, 64, 2, 2), (4, 8, 16, 64, 2, 2)), ((65536, 8192, 512, 8, 2, 1), (65536, 8192, 512, 8, 2, 1)), 'input')
            buf9 = empty_strided_cuda((4, 8, 1, 64, 1, 2), (1024, 128, 4096, 2, 4096, 1), torch.float32)
            buf11 = empty_strided_cuda((4, 8, 1, 64, 1, 2), (1024, 128, 4096, 2, 4096, 1), torch.float32)
            buf10 = empty_strided_cuda((4, 8, 1, 64, 1, 2), (1024, 128, 4096, 2, 4096, 1), torch.float32)
            buf12 = empty_strided_cuda((4, 8, 1, 64, 1, 2), (1024, 128, 4096, 2, 4096, 1), torch.float32)
            # Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22, full_default_3, view_200, add_35, view_201, select_7, select_8, unsqueeze_30, expand_113, mul_47, sum_15, mul_49, sum_16, unsqueeze_31, expand_114, neg_7, mul_51, sum_17, mul_53, sum_18], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add, aten.select_backward, aten.view, aten.select, aten.unsqueeze, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_sum_unsqueeze_view_where_4.run(buf1, buf8, getitem_63, getitem_62, buf9, buf11, buf10, buf12, 4096, 32, stream=raw_stream0)
            del getitem_62
            del getitem_63
            assert_size_stride(cat_27, (4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), 'input')
            buf14 = empty_strided_cuda((4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), torch.float32)
            buf15 = empty_strided_cuda((4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [add_37, add_39, squeeze, squeeze_1, unsqueeze_32, unsqueeze_33, cat_32, squeeze_2, slice_45, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, div_26, neg_8, mul_55, div_27], Original ATen: [aten.add, aten.squeeze, aten.stack, aten.slice, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_mul_neg_pow_slice_sqrt_squeeze_stack_sum_5.run(buf9, buf12, buf10, buf11, cat_27, buf14, buf15, 7168, stream=raw_stream0)
            buf16 = empty_strided_cuda((4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, square_7, sum_10, clamp_min_7, sqrt_7, sum_19, mul_56, div_28, gt_2, where_5, expand_115, pow_19, mul_57, mul_58], Original ATen: [aten.scalar_tensor, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.mul, aten.div, aten.gt, aten.where, aten.expand]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_div_expand_gt_mul_pow_scalar_tensor_sqrt_sum_where_6.run(cat_27, buf14, buf16, 7168, stream=raw_stream0)
            del buf14
            del cat_27
            assert_size_stride_grouped((unsqueeze_15, unsqueeze_14), ((4, 1, 64, 1, 2), (4, 1, 64, 1, 2)), ((0, 256, 4, 4, 2), (0, 256, 4, 4, 2)), 'input')
            buf21 = empty_strided_cuda((4, 7, 64, 4, 2), (3584, 512, 8, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [add_40, select_9, select_10, unsqueeze_34, expand_116, mul_60, mul_62, unsqueeze_35, expand_117, neg_9, mul_64, add_41, mul_66, add_43, cat_35], Original ATen: [aten.add, aten.select, aten.unsqueeze, aten.expand, aten.mul, aten.neg, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_expand_mul_neg_select_stack_unsqueeze_7.run(buf15, buf16, unsqueeze_15, unsqueeze_14, buf21, 14336, stream=raw_stream0)
            del unsqueeze_14
            del unsqueeze_15
            assert_size_stride_grouped((cat_24, sum_7), ((4, 3, 64, 4, 2), (4, 3, 64, 1, 1, 1)), ((1536, 512, 8, 2, 1), (192, 64, 1, 1, 1, 1)), 'input')
            buf24 = reinterpret_tensor(cat_24, (4, 3, 64, 2, 2, 2), (1536, 512, 8, 4, 2, 1), 0); del cat_24  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, e_6, div_30, neg_10, mul_67, div_31, sum_24, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_8.run(buf24, buf21, sum_7, 768, 8, stream=raw_stream0)
            del sum_7
            assert_size_stride(permute, (768, 2, 2), (4, 1, 2), 'input')
            buf25 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_14, view_205, bmm_56], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(permute, reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 4), out=buf25)
            assert_size_stride(permute_2, (768, 2, 2), (4, 1, 2), 'input')
            buf27 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_14, view_205, bmm_58], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(permute_2, reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 4), out=buf27)
            buf29 = empty_strided_cuda((4, 3, 64, 2, 2), (768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, neg_11], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_9.run(buf24, buf29, 3072, stream=raw_stream0)
            buf30 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, neg_11, view_211, bmm_60], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.neg, aten.bmm]
            extern_kernels.bmm(permute, reinterpret_tensor(buf29, (768, 2, 2), (4, 2, 1), 0), out=buf30)
            del permute
            buf32 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, view_214, bmm_62], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(permute_2, reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 0), out=buf32)
            del permute_2
            buf35 = empty_strided_cuda((4, 4, 64, 2, 2, 2), (2048, 512, 8, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_select_slice_backward_stack_view_10.run(buf21, buf25, buf32, buf27, buf30, buf35, 8192, stream=raw_stream0)
            del buf25
            assert_size_stride_grouped((cat_21, sum_6), ((4, 1, 64, 4, 2), (4, 1, 64, 1, 1, 1)), ((512, 512, 8, 2, 1), (64, 64, 1, 1, 1, 1)), 'input')
            buf37 = reinterpret_tensor(cat_21, (4, 1, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), 0); del cat_21  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, e_5, div_34, neg_12, mul_71, div_35, sum_25, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_11.run(buf37, buf35, sum_6, 256, 8, stream=raw_stream0)
            del sum_6
            assert_size_stride(permute_9, (256, 2, 2), (4, 1, 2), 'input')
            buf39 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_18, view_220, bmm_65], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 4), permute_9, out=buf39)
            assert_size_stride(permute_11, (256, 2, 2), (4, 1, 2), 'input')
            buf41 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_18, view_220, bmm_67], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 4), permute_11, out=buf41)
            buf42 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, neg_13], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12.run(buf37, buf42, 1024, stream=raw_stream0)
            buf44 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, neg_13, view_226, bmm_69], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf42, (256, 2, 2), (4, 2, 1), 0), permute_11, out=buf44)
            del permute_11
            buf46 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, view_229, bmm_71], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 0), permute_9, out=buf46)
            del permute_9
            assert_size_stride(permute_8, (256, 2, 2), (4, 1, 2), 'input')
            buf38 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_18, view_220, bmm_64], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_8, reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 4), out=buf38)
            assert_size_stride(permute_10, (256, 2, 2), (4, 1, 2), 'input')
            buf40 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_18, view_220, bmm_66], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_10, reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 4), out=buf40)
            buf43 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, neg_13, view_226, bmm_68], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_8, reinterpret_tensor(buf42, (256, 2, 2), (4, 2, 1), 0), out=buf43)
            del permute_8
            buf45 = reinterpret_tensor(buf42, (256, 2, 2), (4, 2, 1), 0); del buf42  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_49, stack_18, clamp_min_5, sqrt_5, div_35, mul_72, div_36, gt_4, where_7, expand_119, pow_21, mul_73, mul_74, add_53, select_17, view_229, bmm_70], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_10, reinterpret_tensor(buf37, (256, 2, 2), (8, 2, 1), 0), out=buf45)
            del permute_10
            buf48 = empty_strided_cuda((4, 2, 64, 2, 2, 2), (1024, 512, 8, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_select_slice_backward_stack_view_13.run(buf35, buf38, buf45, buf40, buf43, buf48, 4096, stream=raw_stream0)
            assert_size_stride_grouped((div_42, sum_4, cat_18), ((4, 1, 64, 2, 2, 2), (4, 1, 64, 1, 1, 1), (4, 1, 64, 4, 2)), ((512, 512, 8, 4, 2, 1), (64, 64, 1, 1, 1, 1), (512, 512, 8, 2, 1)), 'input')
            buf69 = reinterpret_tensor(cat_18, (4, 1, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), 0); del cat_18  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, neg_16, mul_79, clamp_min_3, sqrt_3, div_43, sum_27, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.neg, aten.mul, aten.clamp_min, aten.sqrt, aten.div, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_14.run(buf69, buf48, div_42, sum_4, 256, 8, stream=raw_stream0)
            del div_42
            del sum_4
            assert_size_stride(permute_24, (256, 2, 2), (4, 1, 2), 'input')
            buf70 = buf45; del buf45  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_24, view_249, bmm_80], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_24, reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 4), out=buf70)
            assert_size_stride(permute_25, (256, 2, 2), (4, 1, 2), 'input')
            buf71 = buf43; del buf43  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_24, view_249, bmm_81], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 4), permute_25, out=buf71)
            assert_size_stride(permute_26, (256, 2, 2), (4, 1, 2), 'input')
            buf72 = buf40; del buf40  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_24, view_249, bmm_82], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_26, reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 4), out=buf72)
            assert_size_stride(permute_27, (256, 2, 2), (4, 1, 2), 'input')
            buf73 = buf38; del buf38  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_24, view_249, bmm_83], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 4), permute_27, out=buf73)
            buf74 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_23, neg_17], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_view_where_12.run(buf69, buf74, 1024, stream=raw_stream0)
            buf75 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_23, neg_17, view_255, bmm_84], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_24, reinterpret_tensor(buf74, (256, 2, 2), (4, 2, 1), 0), out=buf75)
            del permute_24
            buf76 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_23, neg_17, view_255, bmm_85], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf74, (256, 2, 2), (4, 2, 1), 0), permute_27, out=buf76)
            del permute_27
            buf77 = reinterpret_tensor(buf74, (256, 2, 2), (4, 2, 1), 0); del buf74  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_23, view_258, bmm_86], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(permute_26, reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 0), out=buf77)
            del permute_26
            buf78 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_20, full_default_18, view_236, view_239, view_242, add_61, view_245, add_63, cat_40, view_247, add_65, clamp_min_3, sqrt_3, div_43, mul_80, div_44, gt_6, where_9, expand_121, stack_15, pow_23, mul_81, mul_82, add_67, select_23, view_258, bmm_87], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf69, (256, 2, 2), (8, 2, 1), 0), permute_25, out=buf78)
            del permute_25
            assert_size_stride_grouped((div_46, sum_3, cat_17), ((4, 2, 64, 2, 2, 2), (4, 2, 64, 1, 1, 1), (4, 2, 64, 4, 2)), ((1024, 512, 8, 4, 2, 1), (128, 64, 1, 1, 1, 1), (1024, 512, 8, 2, 1)), 'input')
            buf79 = empty_strided_cuda((4, 2, 64, 2, 2, 2), (1024, 512, 8, 4, 2, 1), torch.float32)
            buf80 = buf79; del buf79  # reuse
            buf82 = buf80; del buf80  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_16, full_default_13, view_221, view_224, view_227, add_54, view_230, add_56, cat_38, view_232, add_58, view_234, select_19, full_default_18, view_237, view_240, view_243, add_62, view_246, add_64, cat_41, view_248, add_66, view_250, view_251, view_253, view_254, view_256, add_68, view_257, add_69, view_259, add_70, view_260, add_71, cat_42, view_261, cat_43, view_262, add_72, add_73, neg_18, mul_83, clamp_min_2, sqrt_2, div_47, sum_28, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.neg, aten.mul, aten.clamp_min, aten.sqrt, aten.div, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_backward_sqrt_stack_sum_view_where_15.run(buf82, buf48, buf70, buf77, buf72, buf75, buf73, buf78, buf71, buf76, div_46, sum_3, cat_17, 512, 8, stream=raw_stream0)
            del buf70
            del buf71
            del buf72
            del buf73
            del buf75
            del buf76
            del buf77
            del buf78
            del cat_17
            del div_46
            del sum_3
            assert_size_stride(permute_32, (512, 2, 2), (4, 1, 2), 'input')
            buf83 = reinterpret_tensor(buf69, (512, 2, 2), (4, 2, 1), 0); del buf69  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_26, view_263, bmm_88], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_32, reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 4), out=buf83)
            assert_size_stride(permute_33, (512, 2, 2), (4, 1, 2), 'input')
            buf84 = reinterpret_tensor(buf37, (512, 2, 2), (4, 2, 1), 0); del buf37  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_26, view_263, bmm_89], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 4), permute_33, out=buf84)
            assert_size_stride(permute_34, (512, 2, 2), (4, 1, 2), 'input')
            buf85 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_26, view_263, bmm_90], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_34, reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 4), out=buf85)
            assert_size_stride(permute_35, (512, 2, 2), (4, 1, 2), 'input')
            buf86 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_26, view_263, bmm_91], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 4), permute_35, out=buf86)
            buf87 = empty_strided_cuda((4, 2, 64, 2, 2), (512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, neg_19], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_16.run(buf82, buf87, 2048, stream=raw_stream0)
            buf88 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, neg_19, view_269, bmm_92], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(permute_32, reinterpret_tensor(buf87, (512, 2, 2), (4, 2, 1), 0), out=buf88)
            del permute_32
            buf89 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, neg_19, view_269, bmm_93], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf87, (512, 2, 2), (4, 2, 1), 0), permute_35, out=buf89)
            del permute_35
            buf90 = reinterpret_tensor(buf87, (512, 2, 2), (4, 2, 1), 0); del buf87  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, view_272, bmm_94], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_34, reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 0), out=buf90)
            del permute_34
            buf91 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, clamp_min_2, sqrt_2, div_47, mul_84, div_48, gt_7, where_10, expand_122, stack_14, pow_24, mul_85, mul_86, add_74, select_25, view_272, bmm_95], Original ATen: [aten.scalar_tensor, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.stack, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf82, (512, 2, 2), (8, 2, 1), 0), permute_33, out=buf91)
            del permute_33
            assert_size_stride_grouped((cat_16, sum_2), ((4, 4, 64, 4, 2), (4, 4, 64, 1, 1, 1)), ((2048, 512, 8, 2, 1), (256, 64, 1, 1, 1, 1)), 'input')
            buf47 = empty_strided_cuda((4, 4, 64, 2, 2, 2), (2048, 512, 8, 4, 2, 1), torch.float32)
            buf92 = buf47; del buf47  # reuse
            buf94 = buf92; del buf92  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_12, full_default_8, view_206, view_209, view_212, add_47, view_215, add_49, cat_36, view_217, add_51, view_219, select_15, full_default_13, slice_48, view_222, view_225, view_228, add_55, view_231, add_57, cat_39, view_233, add_59, view_264, view_265, view_267, view_268, view_270, add_75, view_271, add_76, view_273, add_77, view_274, add_78, cat_44, view_275, cat_45, view_276, add_79, add_80, stack_13, clamp_min_1, sqrt_1, item_4, div_50, neg_20, mul_87, div_51, sum_29, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.add, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum, aten.gt, aten.where, aten.expand, aten.pow]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_slice_slice_backward_sqrt_stack_sum_view_where_17.run(buf94, buf35, buf41, buf46, buf39, buf44, buf83, buf90, buf85, buf88, buf86, buf91, buf84, buf89, cat_16, sum_2, 1024, 8, stream=raw_stream0)
            del buf39
            del buf41
            del buf44
            del buf46
            del buf83
            del buf84
            del buf85
            del buf86
            del buf88
            del buf89
            del buf90
            del cat_16
            del sum_2
            buf99 = reinterpret_tensor(buf82, (4, 4, 64, 2, 2), (1024, 256, 4, 2, 1), 0); del buf82  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, neg_21], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_sqrt_stack_where_18.run(buf94, buf99, 4096, stream=raw_stream0)
            assert_size_stride(permute_40, (1024, 2, 2), (4, 1, 2), 'input')
            buf100 = reinterpret_tensor(buf48, (1024, 2, 2), (4, 2, 1), 0); del buf48  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, neg_21, view_283, bmm_100], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(permute_40, reinterpret_tensor(buf99, (1024, 2, 2), (4, 2, 1), 0), out=buf100)
            assert_size_stride(permute_43, (1024, 2, 2), (4, 1, 2), 'input')
            buf101 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, neg_21, view_283, bmm_101], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf99, (1024, 2, 2), (4, 2, 1), 0), permute_43, out=buf101)
            assert_size_stride(permute_42, (1024, 2, 2), (4, 1, 2), 'input')
            buf102 = reinterpret_tensor(buf99, (1024, 2, 2), (4, 2, 1), 0); del buf99  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, view_286, bmm_102], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_42, reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 0), out=buf102)
            assert_size_stride(permute_41, (1024, 2, 2), (4, 1, 2), 'input')
            buf103 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_27, view_286, bmm_103], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 0), permute_41, out=buf103)
            assert_size_stride(permute_1, (768, 2, 2), (4, 1, 2), 'input')
            buf26 = buf32; del buf32  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_14, view_205, bmm_57], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 4), permute_1, out=buf26)
            assert_size_stride(permute_3, (768, 2, 2), (4, 1, 2), 'input')
            buf28 = buf30; del buf30  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_14, view_205, bmm_59], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 4), permute_3, out=buf28)
            buf31 = buf27; del buf27  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, neg_11, view_211, bmm_61], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf29, (768, 2, 2), (4, 2, 1), 0), permute_3, out=buf31)
            del permute_3
            buf33 = reinterpret_tensor(buf29, (768, 2, 2), (4, 2, 1), 0); del buf29  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_203, full_default_7, view_204, select_11, full_default_8, slice_47, stack_20, clamp_min_6, sqrt_6, div_31, mul_68, div_32, gt_3, where_6, expand_118, pow_20, mul_69, mul_70, add_46, select_13, view_214, bmm_63], Original ATen: [aten.scalar_tensor, aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf24, (768, 2, 2), (8, 2, 1), 0), permute_1, out=buf33)
            del buf24
            del permute_1
            buf95 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_28, view_277, bmm_96], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_40, reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 4), out=buf95)
            del permute_40
            buf96 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_28, view_277, bmm_97], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 4), permute_41, out=buf96)
            del permute_41
            buf97 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_28, view_277, bmm_98], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_42, reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 4), out=buf97)
            del permute_42
            buf98 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, stack_13, clamp_min_1, sqrt_1, div_51, mul_88, div_52, gt_8, where_11, expand_123, pow_25, mul_89, mul_90, add_81, select_28, view_277, bmm_99], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf94, (1024, 2, 2), (8, 2, 1), 4), permute_43, out=buf98)
            del permute_43
            assert_size_stride_grouped((select_2, sum_1), ((4, 8, 64, 2, 2, 2), (4, 8, 64, 1, 1, 1)), ((65536, 8192, 8, 4, 2, 1), (512, 64, 1, 1, 1, 1)), 'input')
            buf34 = empty_strided_cuda((4, 8, 64, 2, 2, 2), (4096, 512, 8, 4, 2, 1), torch.float32)
            buf104 = buf34; del buf34  # reuse
            buf105 = reinterpret_tensor(buf91, (4, 8, 64, 1, 1, 1), (512, 64, 1, 2048, 2048, 2048), 0); del buf91  # reuse
            # Topologically Sorted Source Nodes: [view_203, full_default_7, view_204, select_11, full_default_8, slice_46, view_207, view_210, view_213, add_48, view_216, add_50, cat_37, view_218, add_52, view_278, view_279, view_281, view_282, view_284, add_82, view_285, add_83, view_287, add_84, view_288, add_85, cat_46, view_289, cat_47, view_290, add_86, add_87, clamp_min, sqrt, ends, div_54, neg_22, mul_91, sum_30], Original ATen: [aten.stack, aten.slice_backward, aten.view, aten.select, aten.slice, aten.add, aten.clamp_min, aten.sqrt, aten.div, aten.neg, aten.mul, aten.sum]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_mul_neg_select_slice_slice_backward_sqrt_stack_sum_view_19.run(buf104, buf21, buf28, buf33, buf26, buf31, buf95, buf102, buf97, buf100, buf98, buf103, buf96, buf101, select_2, sum_1, buf105, 2048, 8, stream=raw_stream0)
            del buf100
            del buf101
            del buf102
            del buf103
            del buf21
            del buf26
            del buf28
            del buf31
            del buf33
            del buf95
            del buf96
            del buf97
            del buf98
            assert_size_stride_grouped((unsqueeze_20, unsqueeze_19), ((4, 8, 1, 64, 1, 2), (4, 8, 1, 64, 1, 2)), ((2048, 256, 256, 4, 4, 2), (2048, 256, 256, 4, 4, 2)), 'input')
            buf13 = empty_strided_cuda((4, 8, 16, 64, 4, 2), (65536, 8192, 512, 8, 2, 1), torch.float32)
            buf106 = reinterpret_tensor(buf13, (4, 8, 16, 64, 2, 2, 2), (65536, 8192, 512, 8, 4, 2, 1), 0); del buf13  # reuse
            # Topologically Sorted Source Nodes: [square_12, sum_13, clamp_min_8, sqrt_8, div_14, mul_23, div_15, full_default_2, gt_1, where_2, expand_112, pow_14, mul_24, mul_25, add_22, full_default_3, view_200, add_35, view_201, select_7, select_8, unsqueeze_30, expand_113, mul_48, mul_50, unsqueeze_31, expand_114, neg_7, mul_52, add_36, mul_54, add_38, cat_33, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89], Original ATen: [aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.scalar_tensor, aten.gt, aten.where, aten.expand, aten.add, aten.select_backward, aten.view, aten.select, aten.unsqueeze, aten.neg, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_sqrt_stack_sum_unsqueeze_view_where_20.run(buf106, buf1, buf8, unsqueeze_20, unsqueeze_19, buf104, sum_1, buf105, select_2, 262144, stream=raw_stream0)
            del buf105
            del buf8
            del select_2
            del sum_1
            del unsqueeze_19
            del unsqueeze_20
            assert_size_stride_grouped((getitem_59, getitem_58), ((4, 7, 64, 2, 2), (4, 7, 64, 2, 2)), ((4096, 512, 8, 2, 1), (4096, 512, 8, 2, 1)), 'input')
            buf17 = empty_strided_cuda((4, 1, 64, 1, 2), (128, 512, 2, 512, 1), torch.float32)
            buf18 = empty_strided_cuda((4, 1, 64, 1, 2), (128, 512, 2, 512, 1), torch.float32)
            buf19 = empty_strided_cuda((4, 1, 64, 1, 2), (128, 512, 2, 512, 1), torch.float32)
            buf20 = empty_strided_cuda((4, 1, 64, 1, 2), (128, 512, 2, 512, 1), torch.float32)
            # Topologically Sorted Source Nodes: [add_40, select_9, select_10, unsqueeze_34, expand_116, mul_59, sum_20, mul_61, sum_21, unsqueeze_35, expand_117, neg_9, mul_63, sum_22, mul_65, sum_23], Original ATen: [aten.add, aten.select, aten.unsqueeze, aten.expand, aten.mul, aten.sum, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_expand_mul_neg_select_sum_unsqueeze_21.run(buf15, buf16, getitem_59, getitem_58, buf17, buf18, buf19, buf20, 512, 14, stream=raw_stream0)
            del buf15
            del buf16
            del getitem_58
            del getitem_59
            buf22 = reinterpret_tensor(buf1, (4, 1, 64, 2, 2), (256, 1, 4, 2, 1), 0); del buf1  # reuse
            # Topologically Sorted Source Nodes: [add_37, add_39, squeeze, squeeze_1, unsqueeze_32, unsqueeze_33, cat_32, squeeze_2, slice_44, add_42, add_44, squeeze_3, squeeze_4, unsqueeze_36, unsqueeze_37, cat_34, add_45], Original ATen: [aten.add, aten.squeeze, aten.stack, aten.slice]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_slice_squeeze_stack_22.run(buf9, buf12, buf10, buf11, buf17, buf20, buf18, buf19, buf22, 1024, stream=raw_stream0)
            del buf10
            del buf11
            del buf12
            del buf17
            del buf18
            del buf19
            del buf20
            del buf9
            buf107 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_23.run(buf106, buf107, 57344, stream=raw_stream0)
            assert_size_stride(permute_48, (14336, 2, 2), (4, 1, 2), 'input')
            buf108 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98, view_292, bmm_104], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_48, reinterpret_tensor(buf107, (14336, 2, 2), (4, 2, 1), 0), out=buf108)
            assert_size_stride(permute_49, (14336, 2, 2), (4, 1, 2), 'input')
            buf109 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98, view_292, bmm_105], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf107, (14336, 2, 2), (4, 2, 1), 0), permute_49, out=buf109)
            assert_size_stride(permute_50, (14336, 2, 2), (4, 1, 2), 'input')
            buf110 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98, view_292, bmm_106], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_50, reinterpret_tensor(buf107, (14336, 2, 2), (4, 2, 1), 0), out=buf110)
            assert_size_stride(permute_51, (14336, 2, 2), (4, 1, 2), 'input')
            buf111 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_32, clone_98, view_292, bmm_107], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf107, (14336, 2, 2), (4, 2, 1), 0), permute_51, out=buf111)
            buf112 = buf107; del buf107  # reuse
            buf115 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, neg_23, clone_100], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_24.run(buf106, buf112, buf115, 57344, stream=raw_stream0)
            buf113 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, neg_23, view_298, bmm_108], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_48, reinterpret_tensor(buf112, (14336, 2, 2), (4, 2, 1), 0), out=buf113)
            del permute_48
            buf114 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, neg_23, view_298, bmm_109], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf112, (14336, 2, 2), (4, 2, 1), 0), permute_51, out=buf114)
            del permute_51
            buf116 = reinterpret_tensor(buf112, (14336, 2, 2), (4, 2, 1), 0); del buf112  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, clone_100, view_301, bmm_110], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_50, reinterpret_tensor(buf115, (14336, 2, 2), (4, 2, 1), 0), out=buf116)
            del permute_50
            buf117 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_53, select_31, clone_100, view_301, bmm_111], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf115, (14336, 2, 2), (4, 2, 1), 0), permute_49, out=buf117)
            del buf115
            del permute_49
            buf119 = empty_strided_cuda((4, 8, 8, 64, 2, 2, 2), (32768, 4096, 512, 8, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_25.run(buf106, buf108, buf116, buf110, buf113, buf119, 131072, stream=raw_stream0)
            del buf108
            del buf110
            del buf113
            del buf116
            buf120 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_26.run(buf119, buf120, 24576, stream=raw_stream0)
            assert_size_stride(permute_57, (6144, 2, 2), (4, 1, 2), 'input')
            buf122 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101, view_307, bmm_113], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf120, (6144, 2, 2), (4, 2, 1), 0), permute_57, out=buf122)
            assert_size_stride(permute_59, (6144, 2, 2), (4, 1, 2), 'input')
            buf124 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101, view_307, bmm_115], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf120, (6144, 2, 2), (4, 2, 1), 0), permute_59, out=buf124)
            buf125 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            buf128 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, neg_24, clone_103], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_27.run(buf119, buf125, buf128, 24576, stream=raw_stream0)
            buf127 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, neg_24, view_313, bmm_117], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf125, (6144, 2, 2), (4, 2, 1), 0), permute_59, out=buf127)
            del permute_59
            buf130 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, clone_103, view_316, bmm_119], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf128, (6144, 2, 2), (4, 2, 1), 0), permute_57, out=buf130)
            del permute_57
            assert_size_stride(permute_56, (6144, 2, 2), (4, 1, 2), 'input')
            buf121 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101, view_307, bmm_112], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_56, reinterpret_tensor(buf120, (6144, 2, 2), (4, 2, 1), 0), out=buf121)
            assert_size_stride(permute_58, (6144, 2, 2), (4, 1, 2), 'input')
            buf123 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_36, clone_101, view_307, bmm_114], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_58, reinterpret_tensor(buf120, (6144, 2, 2), (4, 2, 1), 0), out=buf123)
            buf126 = reinterpret_tensor(buf120, (6144, 2, 2), (4, 2, 1), 0); del buf120  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, neg_24, view_313, bmm_116], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_56, reinterpret_tensor(buf125, (6144, 2, 2), (4, 2, 1), 0), out=buf126)
            del permute_56
            buf129 = reinterpret_tensor(buf125, (6144, 2, 2), (4, 2, 1), 0); del buf125  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_55, select_35, clone_103, view_316, bmm_118], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_58, reinterpret_tensor(buf128, (6144, 2, 2), (4, 2, 1), 0), out=buf129)
            del buf128
            del permute_58
            buf132 = empty_strided_cuda((4, 8, 4, 64, 2, 2, 2), (16384, 2048, 512, 8, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_28.run(buf119, buf121, buf129, buf123, buf126, buf132, 65536, stream=raw_stream0)
            del buf121
            del buf123
            del buf126
            del buf129
            buf133 = reinterpret_tensor(buf94, (4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), 0); del buf94  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_29.run(buf132, buf133, 8192, stream=raw_stream0)
            assert_size_stride(permute_65, (2048, 2, 2), (4, 1, 2), 'input')
            buf135 = reinterpret_tensor(buf35, (2048, 2, 2), (4, 2, 1), 0); del buf35  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104, view_322, bmm_121], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf133, (2048, 2, 2), (4, 2, 1), 0), permute_65, out=buf135)
            assert_size_stride(permute_67, (2048, 2, 2), (4, 1, 2), 'input')
            buf137 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104, view_322, bmm_123], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf133, (2048, 2, 2), (4, 2, 1), 0), permute_67, out=buf137)
            buf138 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            buf141 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, neg_25, clone_106], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_clone_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_30.run(buf132, buf138, buf141, 8192, stream=raw_stream0)
            buf140 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, neg_25, view_328, bmm_125], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf138, (2048, 2, 2), (4, 2, 1), 0), permute_67, out=buf140)
            del permute_67
            buf143 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, clone_106, view_331, bmm_127], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf141, (2048, 2, 2), (4, 2, 1), 0), permute_65, out=buf143)
            del permute_65
            assert_size_stride(permute_64, (2048, 2, 2), (4, 1, 2), 'input')
            buf134 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104, view_322, bmm_120], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_64, reinterpret_tensor(buf133, (2048, 2, 2), (4, 2, 1), 0), out=buf134)
            assert_size_stride(permute_66, (2048, 2, 2), (4, 1, 2), 'input')
            buf136 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_40, clone_104, view_322, bmm_122], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_66, reinterpret_tensor(buf133, (2048, 2, 2), (4, 2, 1), 0), out=buf136)
            buf139 = reinterpret_tensor(buf133, (2048, 2, 2), (4, 2, 1), 0); del buf133  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, neg_25, view_328, bmm_124], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_64, reinterpret_tensor(buf138, (2048, 2, 2), (4, 2, 1), 0), out=buf139)
            del permute_64
            buf142 = reinterpret_tensor(buf138, (2048, 2, 2), (4, 2, 1), 0); del buf138  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_57, select_39, clone_106, view_331, bmm_126], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(permute_66, reinterpret_tensor(buf141, (2048, 2, 2), (4, 2, 1), 0), out=buf142)
            del permute_66
            buf145 = empty_strided_cuda((4, 8, 2, 64, 2, 2, 2), (8192, 1024, 512, 8, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_31.run(buf132, buf134, buf142, buf136, buf139, buf145, 32768, stream=raw_stream0)
            buf164 = reinterpret_tensor(buf104, (4, 8, 1, 64, 2, 2, 2), (4096, 512, 512, 8, 4, 2, 1), 0); del buf104  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_32.run(buf145, buf164, 16384, stream=raw_stream0)
            assert_size_stride(permute_80, (2048, 2, 2), (4, 1, 2), 'input')
            buf165 = buf142; del buf142  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_46, view_351, bmm_136], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(permute_80, reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 4), out=buf165)
            assert_size_stride(permute_81, (2048, 2, 2), (4, 1, 2), 'input')
            buf166 = buf139; del buf139  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_46, view_351, bmm_137], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 4), permute_81, out=buf166)
            assert_size_stride(permute_82, (2048, 2, 2), (4, 1, 2), 'input')
            buf167 = buf136; del buf136  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_46, view_351, bmm_138], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(permute_82, reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 4), out=buf167)
            assert_size_stride(permute_83, (2048, 2, 2), (4, 1, 2), 'input')
            buf168 = buf134; del buf134  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_46, view_351, bmm_139], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 4), permute_83, out=buf168)
            buf169 = buf141; del buf141  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, neg_27], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_neg_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_33.run(buf164, buf169, 8192, stream=raw_stream0)
            buf170 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, neg_27, view_357, bmm_140], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.neg, aten.bmm]
            extern_kernels.bmm(permute_80, reinterpret_tensor(buf169, (2048, 2, 2), (4, 2, 1), 0), out=buf170)
            del permute_80
            buf171 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, neg_27, view_357, bmm_141], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.neg, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf169, (2048, 2, 2), (4, 2, 1), 0), permute_83, out=buf171)
            del permute_83
            buf172 = reinterpret_tensor(buf169, (2048, 2, 2), (4, 2, 1), 0); del buf169  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, view_360, bmm_142], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(permute_82, reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 0), out=buf172)
            del permute_82
            buf173 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_42, full_default_46, view_338, view_341, view_344, add_108, view_347, add_110, cat_54, view_349, add_112, select_45, view_360, bmm_143], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf164, (2048, 2, 2), (8, 2, 1), 0), permute_81, out=buf173)
            del permute_81
            buf174 = empty_strided_cuda((4, 8, 2, 64, 2, 2, 2), (8192, 1024, 512, 8, 4, 2, 1), torch.float32)
            buf175 = buf174; del buf174  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_38, full_default_42, view_323, view_326, view_329, add_102, view_332, add_104, cat_52, view_334, add_106, view_336, select_41, full_default_46, view_339, view_342, view_345, add_109, view_348, add_111, cat_55, view_350, add_113, view_352, view_353, view_355, view_356, view_358, add_114, view_359, add_115, view_361, add_116, view_362, add_117, cat_56, view_363, cat_57, view_364, add_118, add_119], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_backward_sqrt_stack_view_where_34.run(buf175, buf145, buf165, buf172, buf167, buf170, buf168, buf173, buf166, buf171, 32768, stream=raw_stream0)
            del buf165
            del buf166
            del buf167
            del buf168
            del buf170
            del buf171
            del buf172
            del buf173
            assert_size_stride(permute_88, (4096, 2, 2), (4, 1, 2), 'input')
            buf176 = reinterpret_tensor(buf164, (4096, 2, 2), (4, 2, 1), 0); del buf164  # reuse
            # Topologically Sorted Source Nodes: [select_48, view_365, bmm_144], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_88, reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 4), out=buf176)
            assert_size_stride(permute_89, (4096, 2, 2), (4, 1, 2), 'input')
            buf177 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_48, view_365, bmm_145], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 4), permute_89, out=buf177)
            assert_size_stride(permute_90, (4096, 2, 2), (4, 1, 2), 'input')
            buf178 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_48, view_365, bmm_146], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_90, reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 4), out=buf178)
            assert_size_stride(permute_91, (4096, 2, 2), (4, 1, 2), 'input')
            buf179 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_48, view_365, bmm_147], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 4), permute_91, out=buf179)
            buf180 = empty_strided_cuda((4, 8, 2, 64, 2, 2), (4096, 512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_47, neg_28], Original ATen: [aten.select, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_neg_select_35.run(buf175, buf180, 16384, stream=raw_stream0)
            buf181 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_47, neg_28, view_371, bmm_148], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(permute_88, reinterpret_tensor(buf180, (4096, 2, 2), (4, 2, 1), 0), out=buf181)
            del permute_88
            buf182 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_47, neg_28, view_371, bmm_149], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf180, (4096, 2, 2), (4, 2, 1), 0), permute_91, out=buf182)
            del permute_91
            buf183 = reinterpret_tensor(buf180, (4096, 2, 2), (4, 2, 1), 0); del buf180  # reuse
            # Topologically Sorted Source Nodes: [select_47, view_374, bmm_150], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_90, reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 0), out=buf183)
            del permute_90
            buf184 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_47, view_374, bmm_151], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf175, (4096, 2, 2), (8, 2, 1), 0), permute_89, out=buf184)
            del permute_89
            buf144 = empty_strided_cuda((4, 8, 4, 64, 2, 2, 2), (16384, 2048, 512, 8, 4, 2, 1), torch.float32)
            buf185 = buf144; del buf144  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_34, full_default_38, view_308, view_311, view_314, add_96, view_317, add_98, cat_50, view_319, add_100, view_321, select_37, full_default_42, slice_56, view_324, view_327, view_330, add_103, view_333, add_105, cat_53, view_335, add_107, view_366, view_367, view_369, view_370, view_372, add_120, view_373, add_121, view_375, add_122, view_376, add_123, cat_58, view_377, cat_59, view_378, add_124, add_125], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_36.run(buf185, buf132, buf137, buf143, buf135, buf140, buf176, buf183, buf178, buf181, buf179, buf184, buf177, buf182, 65536, stream=raw_stream0)
            del buf132
            del buf135
            del buf137
            del buf140
            del buf143
            del buf176
            del buf177
            del buf178
            del buf179
            del buf181
            del buf182
            del buf183
            del buf184
            assert_size_stride(permute_96, (8192, 2, 2), (4, 1, 2), 'input')
            buf186 = reinterpret_tensor(buf175, (8192, 2, 2), (4, 2, 1), 0); del buf175  # reuse
            # Topologically Sorted Source Nodes: [select_50, view_379, bmm_152], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_96, reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 4), out=buf186)
            assert_size_stride(permute_97, (8192, 2, 2), (4, 1, 2), 'input')
            buf187 = reinterpret_tensor(buf145, (8192, 2, 2), (4, 2, 1), 0); del buf145  # reuse
            # Topologically Sorted Source Nodes: [select_50, view_379, bmm_153], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 4), permute_97, out=buf187)
            assert_size_stride(permute_98, (8192, 2, 2), (4, 1, 2), 'input')
            buf188 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_50, view_379, bmm_154], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_98, reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 4), out=buf188)
            assert_size_stride(permute_99, (8192, 2, 2), (4, 1, 2), 'input')
            buf189 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_50, view_379, bmm_155], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 4), permute_99, out=buf189)
            buf190 = empty_strided_cuda((4, 8, 4, 64, 2, 2), (8192, 1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_49, neg_29], Original ATen: [aten.select, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_neg_select_37.run(buf185, buf190, 32768, stream=raw_stream0)
            buf191 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_49, neg_29, view_385, bmm_156], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(permute_96, reinterpret_tensor(buf190, (8192, 2, 2), (4, 2, 1), 0), out=buf191)
            del permute_96
            buf192 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_49, neg_29, view_385, bmm_157], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf190, (8192, 2, 2), (4, 2, 1), 0), permute_99, out=buf192)
            del permute_99
            buf193 = reinterpret_tensor(buf190, (8192, 2, 2), (4, 2, 1), 0); del buf190  # reuse
            # Topologically Sorted Source Nodes: [select_49, view_388, bmm_158], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_98, reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 0), out=buf193)
            del permute_98
            buf194 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_49, view_388, bmm_159], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf185, (8192, 2, 2), (8, 2, 1), 0), permute_97, out=buf194)
            del permute_97
            buf131 = empty_strided_cuda((4, 8, 8, 64, 2, 2, 2), (32768, 4096, 512, 8, 4, 2, 1), torch.float32)
            buf195 = buf131; del buf131  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_30, full_default_34, view_293, view_296, view_299, add_90, view_302, add_92, cat_48, view_304, add_94, view_306, select_33, full_default_38, slice_54, view_309, view_312, view_315, add_97, view_318, add_99, cat_51, view_320, add_101, view_380, view_381, view_383, view_384, view_386, add_126, view_387, add_127, view_389, add_128, view_390, add_129, cat_60, view_391, cat_61, view_392, add_130, add_131], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_38.run(buf195, buf119, buf124, buf130, buf122, buf127, buf186, buf193, buf188, buf191, buf189, buf194, buf187, buf192, 131072, stream=raw_stream0)
            del buf119
            del buf122
            del buf124
            del buf127
            del buf130
            del buf186
            del buf187
            del buf188
            del buf189
            del buf191
            del buf192
            assert_size_stride(permute_104, (16384, 2, 2), (4, 1, 2), 'input')
            buf196 = reinterpret_tensor(buf185, (16384, 2, 2), (4, 2, 1), 0); del buf185  # reuse
            # Topologically Sorted Source Nodes: [select_52, view_393, bmm_160], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_104, reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 4), out=buf196)
            assert_size_stride(permute_105, (16384, 2, 2), (4, 1, 2), 'input')
            buf197 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_52, view_393, bmm_161], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 4), permute_105, out=buf197)
            assert_size_stride(permute_106, (16384, 2, 2), (4, 1, 2), 'input')
            buf198 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_52, view_393, bmm_162], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_106, reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 4), out=buf198)
            assert_size_stride(permute_107, (16384, 2, 2), (4, 1, 2), 'input')
            buf199 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_52, view_393, bmm_163], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 4), permute_107, out=buf199)
            buf200 = empty_strided_cuda((4, 8, 8, 64, 2, 2), (16384, 2048, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_51, neg_30], Original ATen: [aten.select, aten.neg]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_neg_select_39.run(buf195, buf200, 65536, stream=raw_stream0)
            buf201 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_51, neg_30, view_399, bmm_164], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(permute_104, reinterpret_tensor(buf200, (16384, 2, 2), (4, 2, 1), 0), out=buf201)
            del permute_104
            buf202 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_51, neg_30, view_399, bmm_165], Original ATen: [aten.select, aten.neg, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf200, (16384, 2, 2), (4, 2, 1), 0), permute_107, out=buf202)
            del permute_107
            buf203 = reinterpret_tensor(buf200, (16384, 2, 2), (4, 2, 1), 0); del buf200  # reuse
            # Topologically Sorted Source Nodes: [select_51, view_402, bmm_166], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(permute_106, reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 0), out=buf203)
            del permute_106
            buf204 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [select_51, view_402, bmm_167], Original ATen: [aten.select, aten.view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf195, (16384, 2, 2), (8, 2, 1), 0), permute_105, out=buf204)
            del buf195
            del permute_105
            buf118 = empty_strided_cuda((4, 8, 16, 64, 2, 2, 2), (65536, 8192, 512, 8, 4, 2, 1), torch.float32)
            buf205 = buf118; del buf118  # reuse
            # Topologically Sorted Source Nodes: [full_default_2, view_202, clamp_min, sqrt, div_55, mul_92, div_56, gt_9, where_12, expand_124, pow_26, mul_93, mul_94, add_88, full_default_33, add_89, view_291, select_29, full_default_34, slice_52, view_294, view_297, view_300, add_91, view_303, add_93, cat_49, view_305, add_95, view_394, view_395, view_397, view_398, view_400, add_132, view_401, add_133, view_403, add_134, view_404, add_135, cat_62, view_405, cat_63, view_406, add_136, add_137], Original ATen: [aten.scalar_tensor, aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.mul, aten.gt, aten.where, aten.expand, aten.pow, aten.add, aten.select_backward, aten.view, aten.select, aten.slice_backward, aten.slice]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clamp_min_div_expand_gt_mul_pow_scalar_tensor_select_select_backward_slice_slice_backward_sqrt_stack_view_where_40.run(buf205, buf106, buf111, buf117, buf109, buf114, buf196, buf203, buf198, buf201, buf199, buf204, buf197, buf202, 262144, stream=raw_stream0)
            del buf106
            del buf109
            del buf111
            del buf114
            del buf117
            del buf196
            del buf197
            del buf198
            del buf199
            del buf201
            assert_size_stride_grouped((getitem_1, getitem), ((4, 128, 64, 2), (4, 128, 64, 2)), ((32768, 256, 4, 2), (32768, 256, 4, 2)), 'input')
            buf206 = reinterpret_tensor(buf194, (4, 128, 64, 1, 1), (8192, 64, 1, 32768, 32768), 0); del buf194  # reuse
            buf207 = reinterpret_tensor(buf193, (4, 128, 64, 1, 1), (8192, 64, 1, 32768, 32768), 0); del buf193  # reuse
            buf208 = empty_strided_cuda((4, 128, 64, 1, 1), (8192, 64, 1, 32768, 32768), torch.float32)
            buf209 = empty_strided_cuda((4, 128, 64, 1, 1), (8192, 64, 1, 32768, 32768), torch.float32)
            # Topologically Sorted Source Nodes: [view_407, select_53, select_54, neg_31, unsqueeze, unsqueeze_2, unsqueeze_5, mul_2, unsqueeze_7, mul_3, cross, mul_96, sum_31, unsqueeze_1, mul, unsqueeze_3, mul_1, outer, mul_98, sum_32, neg_32, neg_33, mul_100, sum_33, mul_102, sum_34], Original ATen: [aten.view, aten.select, aten.neg, aten.unsqueeze, aten.mul, aten.sub, aten.sum, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_mul_neg_select_sub_sum_unsqueeze_view_41.run(buf205, getitem_1, getitem, buf206, buf207, buf208, buf209, 32768, stream=raw_stream0)
            buf210 = reinterpret_tensor(buf204, (4, 128, 64, 2), (16384, 128, 2, 1), 0); del buf204  # reuse
            # Topologically Sorted Source Nodes: [add_138, add_140, squeeze_6, squeeze_7, full_default_58, squeeze_8, squeeze_9, add_142], Original ATen: [aten.add, aten.squeeze, aten.select_backward]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_select_backward_squeeze_42.run(buf207, buf208, buf206, buf209, buf210, 65536, stream=raw_stream0)
            del buf206
            del buf207
            del buf208
            del buf209
            assert_size_stride(primals_2, (4, 128, 64, 2), (16384, 128, 2, 1), 'input')
            primals_2 = copy_if_misaligned(primals_2)
            buf211 = reinterpret_tensor(buf203, (4, 128, 64, 2), (16384, 128, 2, 1), 0); del buf203  # reuse
            buf212 = reinterpret_tensor(buf202, (4, 128, 64, 2), (16384, 128, 2, 1), 0); del buf202  # reuse
            buf213 = buf212; del buf212  # reuse
            buf214 = buf213; del buf213  # reuse
            buf215 = buf211; del buf211  # reuse
            buf216 = buf215; del buf215  # reuse
            # Topologically Sorted Source Nodes: [view_407, select_53, select_54, neg_31, r, mul_95, unsqueeze, unsqueeze_2, unsqueeze_5, unsqueeze_7, i, mul_97, unsqueeze_1, unsqueeze_3, neg_32, neg_33, mul_99, add_139, mul_101, add_141, neg_34, mul_103, mul_104, sum_35, sum_36, squeeze_10, squeeze_11, mul_105, mul_106, sum_37, sum_38, squeeze_12, add_143, squeeze_13, add_144, mul_107, mul_108, sum_39, sum_40, squeeze_14, add_145, squeeze_15, add_146, mul_109, mul_110, sum_41, sum_42, squeeze_16, add_147, squeeze_17, add_148], Original ATen: [aten.view, aten.select, aten.neg, aten.unsqueeze, aten.mul, aten.add, aten.sum, aten.squeeze]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_mul_neg_select_squeeze_sum_unsqueeze_view_43.run(buf214, buf216, buf205, primals_2, getitem_1, getitem, 65536, stream=raw_stream0)
            del buf205
            del getitem
            del getitem_1
            del primals_2
            buf217 = empty_strided_cuda((4, 128, 64, 2, 2), (32768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [unsqueeze_38, unsqueeze_39, cat_64], Original ATen: [aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_stack_44.run(buf216, buf214, buf217, 131072, stream=raw_stream0)
            del buf214
            del buf216
        return (buf217, buf210, reinterpret_tensor(buf22, (4, 64, 2, 2), (256, 4, 2, 1), 0), )

runner = Runner(partitions=[])
call = runner.call
recursively_apply_fns = runner.recursively_apply_fns


def get_args():
    from torch._dynamo.testing import rand_strided
    _shared_storage_1 = rand_strided((131072,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_2 = rand_strided((262144,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_15 = rand_strided((16384,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_16 = rand_strided((256,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_18 = rand_strided((8192,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_19 = rand_strided((131072,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_32 = rand_strided((4096,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_33 = rand_strided((2048,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_60 = rand_strided((32768,), (1,), device='cuda:0', dtype=torch.float32)
    _shared_storage_61 = rand_strided((16384,), (1,), device='cuda:0', dtype=torch.float32)
    primals_2 = rand_strided((4, 128, 64, 2), (16384, 128, 2, 1), device='cuda:0', dtype=torch.float32)
    getitem = torch.as_strided(_shared_storage_1, (4, 128, 64, 2), (32768, 256, 4, 2))
    getitem_1 = torch.as_strided(_shared_storage_1, (4, 128, 64, 2), (32768, 256, 4, 2))
    select_2 = torch.as_strided(_shared_storage_2, (4, 8, 64, 2, 2, 2), (65536, 8192, 8, 4, 2, 1))
    sum_1 = rand_strided((4, 8, 64, 1, 1, 1), (512, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    cat_16 = rand_strided((4, 4, 64, 4, 2), (2048, 512, 8, 2, 1), device='cuda:0', dtype=torch.float32)
    sum_2 = rand_strided((4, 4, 64, 1, 1, 1), (256, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    cat_17 = rand_strided((4, 2, 64, 4, 2), (1024, 512, 8, 2, 1), device='cuda:0', dtype=torch.float32)
    sum_3 = rand_strided((4, 2, 64, 1, 1, 1), (128, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    cat_18 = rand_strided((4, 1, 64, 4, 2), (512, 512, 8, 2, 1), device='cuda:0', dtype=torch.float32)
    sum_4 = rand_strided((4, 1, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    sqrt_4 = rand_strided((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    cat_21 = rand_strided((4, 1, 64, 4, 2), (512, 512, 8, 2, 1), device='cuda:0', dtype=torch.float32)
    sum_6 = rand_strided((4, 1, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    cat_24 = rand_strided((4, 3, 64, 4, 2), (1536, 512, 8, 2, 1), device='cuda:0', dtype=torch.float32)
    sum_7 = rand_strided((4, 3, 64, 1, 1, 1), (192, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    getitem_58 = torch.as_strided(_shared_storage_15, (4, 7, 64, 2, 2), (4096, 512, 8, 2, 1))
    getitem_59 = torch.as_strided(_shared_storage_15, (4, 7, 64, 2, 2), (4096, 512, 8, 2, 1))
    unsqueeze_14 = torch.as_strided(_shared_storage_16, (4, 1, 64, 1, 2), (0, 256, 4, 4, 2))
    unsqueeze_15 = torch.as_strided(_shared_storage_16, (4, 1, 64, 1, 2), (0, 256, 4, 4, 2))
    cat_27 = rand_strided((4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    getitem_62 = torch.as_strided(_shared_storage_2, (4, 8, 16, 64, 2, 2), (65536, 8192, 512, 8, 2, 1))
    getitem_63 = torch.as_strided(_shared_storage_2, (4, 8, 16, 64, 2, 2), (65536, 8192, 512, 8, 2, 1))
    unsqueeze_19 = torch.as_strided(_shared_storage_18, (4, 8, 1, 64, 1, 2), (2048, 256, 256, 4, 4, 2))
    unsqueeze_20 = torch.as_strided(_shared_storage_18, (4, 8, 1, 64, 1, 2), (2048, 256, 256, 4, 4, 2))
    getitem_66 = torch.as_strided(_shared_storage_19, (4, 128, 64), (32768, 256, 4))
    getitem_67 = torch.as_strided(_shared_storage_19, (4, 128, 64), (32768, 256, 4))
    getitem_68 = torch.as_strided(_shared_storage_19, (4, 128, 64), (32768, 256, 4))
    getitem_69 = torch.as_strided(_shared_storage_19, (4, 128, 64), (32768, 256, 4))
    select_3 = torch.as_strided(_shared_storage_19, (4, 64, 2, 2), (32768, 4, 2, 1))
    permute = rand_strided((768, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_1 = rand_strided((768, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_2 = rand_strided((768, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_3 = rand_strided((768, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_8 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_9 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_10 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_11 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    div_38 = rand_strided((4, 0, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    mul_76 = rand_strided((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.float32)
    gt_5 = rand_strided((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), device='cuda:0', dtype=torch.bool)
    mul_77 = rand_strided((4, 0, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    permute_16 = torch.as_strided(_shared_storage_32, (0, 2, 2), (4, 1, 2))
    permute_17 = torch.as_strided(_shared_storage_33, (0, 2, 2), (4, 1, 2))
    permute_18 = torch.as_strided(_shared_storage_32, (0, 2, 2), (4, 1, 2))
    permute_19 = torch.as_strided(_shared_storage_33, (0, 2, 2), (4, 1, 2))
    div_42 = rand_strided((4, 1, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    permute_24 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_25 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_26 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_27 = rand_strided((256, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    div_46 = rand_strided((4, 2, 64, 2, 2, 2), (1024, 512, 8, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    permute_32 = rand_strided((512, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_33 = rand_strided((512, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_34 = rand_strided((512, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_35 = rand_strided((512, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_40 = rand_strided((1024, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_41 = rand_strided((1024, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_42 = rand_strided((1024, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_43 = rand_strided((1024, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_48 = rand_strided((14336, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_49 = rand_strided((14336, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_50 = rand_strided((14336, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_51 = rand_strided((14336, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_56 = rand_strided((6144, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_57 = rand_strided((6144, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_58 = rand_strided((6144, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_59 = rand_strided((6144, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_64 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_65 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_66 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_67 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_72 = torch.as_strided(_shared_storage_60, (0, 2, 2), (4, 1, 2))
    permute_73 = torch.as_strided(_shared_storage_61, (0, 2, 2), (4, 1, 2))
    permute_74 = torch.as_strided(_shared_storage_60, (0, 2, 2), (4, 1, 2))
    permute_75 = torch.as_strided(_shared_storage_61, (0, 2, 2), (4, 1, 2))
    permute_80 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_81 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_82 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_83 = rand_strided((2048, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_88 = rand_strided((4096, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_89 = rand_strided((4096, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_90 = rand_strided((4096, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_91 = rand_strided((4096, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_96 = rand_strided((8192, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_97 = rand_strided((8192, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_98 = rand_strided((8192, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_99 = rand_strided((8192, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_104 = rand_strided((16384, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_105 = rand_strided((16384, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_106 = rand_strided((16384, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    permute_107 = rand_strided((16384, 2, 2), (4, 1, 2), device='cuda:0', dtype=torch.float32)
    tangents_1 = rand_strided((4, 128, 64, 3), (24576, 192, 3, 1), device='cuda:0', dtype=torch.float32)
    tangents_2 = rand_strided((4, 64, 2, 2), (256, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    return [primals_2, getitem, getitem_1, select_2, sum_1, cat_16, sum_2, cat_17, sum_3, cat_18, sum_4, sqrt_4, cat_21, sum_6, cat_24, sum_7, getitem_58, getitem_59, unsqueeze_14, unsqueeze_15, cat_27, getitem_62, getitem_63, unsqueeze_19, unsqueeze_20, getitem_66, getitem_67, getitem_68, getitem_69, select_3, permute, permute_1, permute_2, permute_3, permute_8, permute_9, permute_10, permute_11, div_38, mul_76, gt_5, mul_77, permute_16, permute_17, permute_18, permute_19, div_42, permute_24, permute_25, permute_26, permute_27, div_46, permute_32, permute_33, permute_34, permute_35, permute_40, permute_41, permute_42, permute_43, permute_48, permute_49, permute_50, permute_51, permute_56, permute_57, permute_58, permute_59, permute_64, permute_65, permute_66, permute_67, permute_72, permute_73, permute_74, permute_75, permute_80, permute_81, permute_82, permute_83, permute_88, permute_89, permute_90, permute_91, permute_96, permute_97, permute_98, permute_99, permute_104, permute_105, permute_106, permute_107, tangents_1, tangents_2]


def benchmark_compiled_module(args, times=10, repeat=10):
    from torch._inductor.utils import print_performance
    fn = lambda: call(list(args))
    return print_performance(fn, times=times, repeat=repeat, device='cuda')


if __name__ == "__main__":
    from torch._inductor.wrapper_benchmark import compiled_module_main
    args = get_args()
    compiled_module_main('None', lambda times, repeat: benchmark_compiled_module(args, times=times, repeat=repeat))
