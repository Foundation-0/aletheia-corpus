# AOT ID: ['0_forward']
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


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/y6/cy6a33hxs7nbate2vljepxypwvkqlwukzoowo7xmzgtfiiaupvrr.py
# Topologically Sorted Source Nodes: [unbind, unsqueeze, unsqueeze_1, mul, unsqueeze_2, unsqueeze_3, mul_1, outer, unsqueeze_5, mul_2, unsqueeze_7, mul_3, cross, r, i, eye, mul_4, mul_5, sub_1, sub_2, mul_6, mul_7, add_1, neg, matrices], Original ATen: [aten.unbind, aten.unsqueeze, aten.mul, aten.add, aten.sub, aten.select, aten.eye, aten.neg, aten.stack]
# Source node to ATen node mapping:
#   add_1 => add_1
#   cross => sub
#   eye => convert_element_type, eq, iota, unsqueeze_12
#   i => select_1, unsqueeze_10, unsqueeze_11
#   matrices => cat
#   mul => mul
#   mul_1 => mul_1
#   mul_2 => mul_2
#   mul_3 => mul_3
#   mul_4 => mul_4
#   mul_5 => mul_5
#   mul_6 => mul_6
#   mul_7 => mul_7
#   neg => neg
#   outer => add
#   r => select, unsqueeze_8, unsqueeze_9
#   sub_1 => sub_1
#   sub_2 => sub_2
#   unbind => unbind
#   unsqueeze => unsqueeze
#   unsqueeze_1 => unsqueeze_1
#   unsqueeze_2 => unsqueeze_2
#   unsqueeze_3 => unsqueeze_3
#   unsqueeze_5 => unsqueeze_5
#   unsqueeze_7 => unsqueeze_7
# Graph fragment:
#   %primals_2 : Tensor "f32[4, 128, 64, 2][16384, 128, 2, 1]cuda:0" = PlaceHolder[target=primals_2]
#   %primals_1 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=primals_1]
#   %unbind : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%primals_1, -1), kwargs = {})
#   %unsqueeze : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -1), kwargs = {})
#   %unsqueeze_1 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %mul : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze, %unsqueeze_1), kwargs = {})
#   %unsqueeze_2 : Tensor "f32[4, 128, 64, 2, 1][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -1), kwargs = {})
#   %unsqueeze_3 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %mul_1 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_2, %unsqueeze_3), kwargs = {})
#   %add : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul, %mul_1), kwargs = {})
#   %unsqueeze_5 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem, -2), kwargs = {})
#   %mul_2 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_2, %unsqueeze_5), kwargs = {})
#   %unsqueeze_7 : Tensor "f32[4, 128, 64, 1, 2][32768, 256, 4, 4, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_1, -2), kwargs = {})
#   %mul_3 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze, %unsqueeze_7), kwargs = {})
#   %sub : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_2, %mul_3), kwargs = {})
#   %select : Tensor "f32[4, 128, 64][16384, 128, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%primals_2, 3, 0), kwargs = {})
#   %unsqueeze_8 : Tensor "f32[4, 128, 64, 1][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select, 3), kwargs = {})
#   %unsqueeze_9 : Tensor "f32[4, 128, 64, 1, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%unsqueeze_8, 4), kwargs = {})
#   %select_1 : Tensor "f32[4, 128, 64][16384, 128, 2]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.select.int](args = (%primals_2, 3, 1), kwargs = {})
#   %unsqueeze_10 : Tensor "f32[4, 128, 64, 1][16384, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%select_1, 3), kwargs = {})
#   %unsqueeze_11 : Tensor "f32[4, 128, 64, 1, 1][16384, 128, 2, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%unsqueeze_10, 4), kwargs = {})
#   %iota : Tensor "u8[2][1]cuda:0"[num_users=2] = call_function[target=torch.ops.prims.iota.default](args = (2,), kwargs = {start: 0, step: 1, dtype: torch.uint8, device: cuda:0, requires_grad: False})
#   %unsqueeze_12 : Tensor "u8[2, 1][1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%iota, -1), kwargs = {})
#   %eq : Tensor "b8[2, 2][2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.eq.Tensor](args = (%unsqueeze_12, %iota), kwargs = {})
#   %convert_element_type : Tensor "f32[2, 2][2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.prims.convert_element_type.default](args = (%eq, torch.float32), kwargs = {})
#   %mul_4 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_9, %add), kwargs = {})
#   %mul_5 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_11, %sub), kwargs = {})
#   %sub_1 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_4, %mul_5), kwargs = {})
#   %sub_2 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%convert_element_type, %sub_1), kwargs = {})
#   %mul_6 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_11, %add), kwargs = {})
#   %mul_7 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%unsqueeze_9, %sub), kwargs = {})
#   %add_1 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_6, %mul_7), kwargs = {})
#   %neg : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.neg.default](args = (%add_1,), kwargs = {})
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_2, %neg], 3), kwargs = {})
#   return %cat
triton_poi_fused_add_eye_mul_neg_select_stack_sub_unbind_unsqueeze_0 = async_compile.triton('triton_poi_fused_add_eye_mul_neg_select_stack_sub_unbind_unsqueeze_0', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 262144}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_eye_mul_neg_select_stack_sub_unbind_unsqueeze_0', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 12, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2097152}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_eye_mul_neg_select_stack_sub_unbind_unsqueeze_0(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 262144
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x2 = xindex // 8
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x1).to(tl.int16).to(tl.uint8)
    tmp8 = (tmp7).to(tl.uint8)
    tmp9 = (x0).to(tl.int16).to(tl.uint8)
    tmp10 = (tmp9).to(tl.uint8)
    tmp11 = tmp8 == tmp10
    tmp12 = tmp11.to(tl.float32)
    tmp13 = tl.load(in_ptr0 + (2*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp14 = tl.load(in_ptr1 + (2*(x1) + 4*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp15 = tl.load(in_ptr1 + (2*x0 + 4*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tl.load(in_ptr1 + (1 + 2*(x1) + 4*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.load(in_ptr1 + (1 + 2*x0 + 4*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp19 = tmp17 * tmp18
    tmp20 = tmp16 + tmp19
    tmp21 = tmp13 * tmp20
    tmp22 = tl.load(in_ptr0 + (1 + 2*x2), tmp6, eviction_policy='evict_last', other=0.0)
    tmp23 = tmp17 * tmp15
    tmp24 = tmp14 * tmp18
    tmp25 = tmp23 - tmp24
    tmp26 = tmp22 * tmp25
    tmp27 = tmp21 - tmp26
    tmp28 = tmp12 - tmp27
    tmp29 = tl.full(tmp28.shape, 0.0, tmp28.dtype)
    tmp30 = tl.where(tmp6, tmp28, tmp29)
    tmp31 = tmp0 >= tmp5
    tmp32 = tl.full([1], 4, tl.int64)
    tmp33 = tmp0 < tmp32
    tmp34 = tl.load(in_ptr0 + (1 + 2*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp35 = tl.load(in_ptr1 + (2*((-2) + x1) + 4*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp36 = tl.load(in_ptr1 + (2*x0 + 4*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp37 = tmp35 * tmp36
    tmp38 = tl.load(in_ptr1 + (1 + 2*((-2) + x1) + 4*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp39 = tl.load(in_ptr1 + (1 + 2*x0 + 4*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp40 = tmp38 * tmp39
    tmp41 = tmp37 + tmp40
    tmp42 = tmp34 * tmp41
    tmp43 = tl.load(in_ptr0 + (2*x2), tmp31, eviction_policy='evict_last', other=0.0)
    tmp44 = tmp38 * tmp36
    tmp45 = tmp35 * tmp39
    tmp46 = tmp44 - tmp45
    tmp47 = tmp43 * tmp46
    tmp48 = tmp42 + tmp47
    tmp49 = -tmp48
    tmp50 = tl.full(tmp49.shape, 0.0, tmp49.dtype)
    tmp51 = tl.where(tmp31, tmp49, tmp50)
    tmp52 = tl.where(tmp6, tmp30, tmp51)
    tl.store(out_ptr0 + (x4), tmp52, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/zb/czbfrjc7xixkistsilw62yjxfuivug42nizvxxyebta6n5hbsnol.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_46, unbind_15, matmul_28], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_46 => slice_21
#   matmul_28 => clone_49
#   matrices => view
#   matrices_1 => view_1
#   unbind_15 => unbind_15
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_21 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_15 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_21, -3), kwargs = {})
#   %clone_49 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_56,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_49
triton_poi_fused_clone_slice_stack_unbind_view_1 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_1', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_1', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 688128}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_1(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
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
    tl.store(out_ptr0 + (x4), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ym/cym26ayyom73qkc5ncap5an75fdkslvxdlmbkazv33btq3dozp3a.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_46, unbind_15, matmul_29], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_46 => slice_21
#   matmul_29 => clone_51
#   matrices => view
#   matrices_1 => view_1
#   unbind_15 => unbind_15
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_21 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_15 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_21, -3), kwargs = {})
#   %clone_51 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_58,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_51
triton_poi_fused_clone_slice_stack_unbind_view_2 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_2', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_2', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 688128}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_2(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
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


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/af/cafyxhwh7p2k6owt5bl4hj3sjn5uxpmmo4267lweyomceicqbrhk.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, unbind_1, matmul], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_4 => slice_1
#   matmul => clone
#   matrices => view
#   matrices_1 => view_1
#   unbind_1 => unbind_1
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_1 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_1 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_1, -3), kwargs = {})
#   %clone : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone
triton_poi_fused_clone_slice_stack_unbind_view_3 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_3', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_3', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_3(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/vs/cvs775e5k6kewmdzgn33brekvm75u7qlf5ujzh5eekrtajrzwrzi.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_5, unbind_2, matmul], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_5 => slice_2
#   matmul => clone_1
#   matrices => view
#   matrices_1 => view_1
#   unbind_2 => unbind_2
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_2 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 0, 15, 2), kwargs = {})
#   %unbind_2 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_2, -3), kwargs = {})
#   %clone_1 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_1,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_1
triton_poi_fused_clone_slice_stack_unbind_view_4 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_4', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_4', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_4(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/fs/cfsnbkqmoot66owsemfcvlqlpxklx2ua5dmiy2lmjbva7h6tbnxg.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, unbind_1, matmul_1], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_4 => slice_1
#   matmul_1 => clone_2
#   matrices => view
#   matrices_1 => view_1
#   unbind_1 => unbind_1
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_1 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_1 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_1, -3), kwargs = {})
#   %clone_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_2,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_2
triton_poi_fused_clone_slice_stack_unbind_view_5 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_5', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_5', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_5(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (516 + x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/vh/cvhhdqlog7ew7a6y3ahrdpg7sdqv75n2v3q3getreqdoct7w2t2q.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_5, unbind_2, matmul_1], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   getitem_5 => slice_2
#   matmul_1 => clone_3
#   matrices => view
#   matrices_1 => view_1
#   unbind_2 => unbind_2
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %slice_2 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 0, 15, 2), kwargs = {})
#   %unbind_2 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_2, -3), kwargs = {})
#   %clone_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_3,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_3
triton_poi_fused_clone_slice_stack_unbind_view_6 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_6', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_6', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_6(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/en/cenp4ddyv76tzppk6eey27shbotwh4fkcaswvjkpyzw4c2njddkp.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_40, unbind_13, matmul_24], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_40 => slice_17
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_24 => clone_41
#   matmul_3 => view_13
#   sub_3 => sub_3
#   unbind_13 => unbind_13
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_17 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_13 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_17, -3), kwargs = {})
#   %clone_41 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_48,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_41
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_7 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_7', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_7', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 589824}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_7(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = ((xindex // 256) % 3)
    x4 = xindex // 768
    x5 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (512 + x0 + 2*(x1) + 4*x2 + 512*x3 + 2048*x4), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (512 + x0 + 2*(x1) + 4*x2 + 512*x3 + 2048*x4), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (512 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3 + 2048*x4), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (512 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3 + 2048*x4), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/eg/cegijz2n7r2wsl7uo3ssfp4hjg7eral5kwvud4vgu3w3epgg4hma.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_40, unbind_13, matmul_25], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_40 => slice_17
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_25 => clone_43
#   matmul_3 => view_13
#   sub_3 => sub_3
#   unbind_13 => unbind_13
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_17 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_13 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_17, -3), kwargs = {})
#   %clone_43 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_50,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_43
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_8 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_8', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_8', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 589824}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_8(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = ((xindex // 256) % 3)
    x4 = xindex // 768
    x6 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (512 + x0 + 2*(2 + x1) + 4*x2 + 512*x3 + 2048*x4), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (512 + x0 + 2*(2 + x1) + 4*x2 + 512*x3 + 2048*x4), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (512 + x0 + 2*(x1) + 4*x2 + 512*x3 + 2048*x4), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (512 + x0 + 2*(x1) + 4*x2 + 512*x3 + 2048*x4), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x6), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/kb/ckbfk2hqjoiigz5p4pd5lmjs5j25xqsknx4jlajzkqmspzb4an5r.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, unbind_3, matmul_4], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_10 => slice_3
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_3 => view_13
#   matmul_4 => clone_8
#   sub_3 => sub_3
#   unbind_3 => unbind_3
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_3 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_3 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_3, -3), kwargs = {})
#   %clone_8 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_8,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_8
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_9 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_9', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_9', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_9(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/z7/cz7nhta7hwlzz272kot7dfclqaet22et43svwqhtcaxoe7xjnsfd.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_11, unbind_4, matmul_4], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_11 => slice_4
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_3 => view_13
#   matmul_4 => clone_9
#   sub_3 => sub_3
#   unbind_4 => unbind_4
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_4 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 0, 7, 2), kwargs = {})
#   %unbind_4 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_4, -3), kwargs = {})
#   %clone_9 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_9,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_9
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_10 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_10', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_10', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_10(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/sb/csbujuxoxxboy4wuu2x5x44mvs2ag7j2pqnzgvpadadooo36kair.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, unbind_3, matmul_5], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_10 => slice_3
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_3 => view_13
#   matmul_5 => clone_10
#   sub_3 => sub_3
#   unbind_3 => unbind_3
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_3 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_3 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_3, -3), kwargs = {})
#   %clone_10 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_10,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_10
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_11 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_11', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_11', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_11(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/6f/c6foklzujnrpnullml5mjirtougyia6jbx6fejw7l76q6rd3zaow.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_11, unbind_4, matmul_5], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_2 => add_2
#   getitem_11 => slice_4
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_3 => view_13
#   matmul_5 => clone_11
#   sub_3 => sub_3
#   unbind_4 => unbind_4
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_4 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 0, 7, 2), kwargs = {})
#   %unbind_4 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_4, -3), kwargs = {})
#   %clone_11 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_11,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_11
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_12 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_12', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_12', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_12(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/q6/cq6rhbyyp4jhcmfcc2rumltwvfbkm4kqbztuqwdo5m7l5yi4j7az.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_34, unbind_11, matmul_20], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_34 => slice_13
#   item_1 => cat_2, view_27
#   matmul_20 => clone_33
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   sub_4 => sub_4
#   unbind_11 => unbind_11
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_13 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_11 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_13, -3), kwargs = {})
#   %clone_33 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_40,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_33
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_13 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_13', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_13', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_13(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (512 + x0 + 2*(x1) + 4*x2 + 1024*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (512 + x0 + 2*(x1) + 4*x2 + 1024*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (512 + x0 + 2*((-2) + x1) + 4*x2 + 1024*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (512 + x0 + 2*((-2) + x1) + 4*x2 + 1024*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/uw/cuwsednxwtlvyzadugtacziqfozudnjt7cjxlbudfv6melqd6wh3.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_34, unbind_11, matmul_21], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_34 => slice_13
#   item_1 => cat_2, view_27
#   matmul_21 => clone_35
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   sub_4 => sub_4
#   unbind_11 => unbind_11
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_13 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_11 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_13, -3), kwargs = {})
#   %clone_35 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_42,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_35
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_14 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_14', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_14', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_14(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (512 + x0 + 2*(2 + x1) + 4*x2 + 1024*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (512 + x0 + 2*(2 + x1) + 4*x2 + 1024*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (512 + x0 + 2*(x1) + 4*x2 + 1024*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (512 + x0 + 2*(x1) + 4*x2 + 1024*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/un/cunsn7h4aky4tvvx6k5qifcgltea2ll753jkk3rpxhdgd6z432sm.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, unbind_5, matmul_8], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_16 => slice_5
#   item_1 => cat_2, view_27
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   matmul_8 => clone_16
#   sub_4 => sub_4
#   unbind_5 => unbind_5
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_5 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_5 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_5, -3), kwargs = {})
#   %clone_16 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_16,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_16
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_15 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_15', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_15', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_15(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/5m/c5mjzoubzaq74ujgrhdqlkhelftsepnsziydvv5npakhnqtid2ur.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_17, unbind_6, matmul_8], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_17 => slice_6
#   item_1 => cat_2, view_27
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   matmul_8 => clone_17
#   sub_4 => sub_4
#   unbind_6 => unbind_6
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_6 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 0, 3, 2), kwargs = {})
#   %unbind_6 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_6, -3), kwargs = {})
#   %clone_17 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_17,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_17
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_16 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_16', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_16', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_16(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/7y/c7y3qohpmzyzdhytd2ssyouh6acki66j6ay2aaa4emlrowzfm4n4.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, unbind_5, matmul_9], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_16 => slice_5
#   item_1 => cat_2, view_27
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   matmul_9 => clone_18
#   sub_4 => sub_4
#   unbind_5 => unbind_5
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_5 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_5 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_5, -3), kwargs = {})
#   %clone_18 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_18,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_18
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_17 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_17', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_17', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_17(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/rc/crcaxvdkhjujgbqoevwqqlr4tgb75h2rg4hxhflrt3inmnxwfdax.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_17, unbind_6, matmul_9], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_3 => add_3
#   getitem_17 => slice_6
#   item_1 => cat_2, view_27
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   matmul_9 => clone_19
#   sub_4 => sub_4
#   unbind_6 => unbind_6
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_6 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 0, 3, 2), kwargs = {})
#   %unbind_6 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_6, -3), kwargs = {})
#   %clone_19 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_19,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_19
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_18 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_18', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_18', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_18(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/2s/c2shkccztlhsrqw7ttjf2kao7tgvrpm7mjpune3h2pg5qqbzenby.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, unbind_7, matmul_12], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_4 => add_4
#   getitem_22 => slice_7
#   item_2 => cat_3, view_40
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_12 => clone_24
#   matmul_8 => view_30
#   matmul_9 => view_33
#   sub_5 => sub_5
#   unbind_7 => unbind_7
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_7 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_7 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_7, -3), kwargs = {})
#   %clone_24 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_24,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_24
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_19 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_19', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_19', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_19(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/jr/cjrsmsmhnnw7sy3txl33rmt4rzvcpguyn5ezk64gt5ydlzorqgxk.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_23, unbind_8, matmul_12], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_4 => add_4
#   getitem_23 => slice_8
#   item_2 => cat_3, view_40
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_12 => clone_25
#   matmul_8 => view_30
#   matmul_9 => view_33
#   sub_5 => sub_5
#   unbind_8 => unbind_8
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_8 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 0, 1, 2), kwargs = {})
#   %unbind_8 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_8, -3), kwargs = {})
#   %clone_25 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_25,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_25
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_20 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_20', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_20', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_20(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x4 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/iw/ciwbppnyvgoley25e6zhzhmnjnzt6ykmvaly2e4gh4suw5kniweb.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, unbind_7, matmul_13], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_4 => add_4
#   getitem_22 => slice_7
#   item_2 => cat_3, view_40
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_13 => clone_26
#   matmul_8 => view_30
#   matmul_9 => view_33
#   sub_5 => sub_5
#   unbind_7 => unbind_7
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_7 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_7 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_7, -3), kwargs = {})
#   %clone_26 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_26,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_26
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_21 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_21', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_21', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_21(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (256 + x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (256 + x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/xk/cxka4umqvsprkp2drpaigtyh5ldyjkur3bteknx2kwh7v57c6l5p.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_23, unbind_8, matmul_13], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   add_4 => add_4
#   getitem_23 => slice_8
#   item_2 => cat_3, view_40
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_13 => clone_27
#   matmul_8 => view_30
#   matmul_9 => view_33
#   sub_5 => sub_5
#   unbind_8 => unbind_8
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_8 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 0, 1, 2), kwargs = {})
#   %unbind_8 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_8, -3), kwargs = {})
#   %clone_27 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_27,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_27
triton_poi_fused_add_clone_slice_stack_sub_unbind_view_22 = async_compile.triton('triton_poi_fused_add_clone_slice_stack_sub_unbind_view_22', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_clone_slice_stack_sub_unbind_view_22', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 196608}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_clone_slice_stack_sub_unbind_view_22(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 2)
    x0 = (xindex % 2)
    x2 = ((xindex // 4) % 64)
    x3 = xindex // 256
    x5 = xindex
    tmp0 = (2 + x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (2 + x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(2 + x1) + 4*x2 + 512*x3), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*(x1) + 4*x2 + 512*x3), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x5), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/gd/cgdubdgiyivdvcehpx6ibg2g3czf7ul22shtltwwnxdbo2f4kfgd.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, narrow, evens], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_4 => add_4
#   evens => clone_32
#   item_2 => cat_3, view_40
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_8 => view_30
#   matmul_9 => view_33
#   narrow => slice_11
#   sub_5 => sub_5
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_11 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 0, 1), kwargs = {})
#   %clone_32 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%slice_11,), kwargs = {})
#   return %clone_32
triton_poi_fused_add_cat_slice_stack_sub_view_23 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_23', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_23', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_23(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x6 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x4 = xindex // 512
    x7 = (xindex % 512)
    tmp0 = (x6).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x6).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 512*x4), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 512*x4), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 512*x4), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 512*x4), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x7 + 1024*x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/xc/cxcsxlqsnbmxa5ixhka3grkgtw245no4jvpnrvm2wheb7q3dhfpg.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack]
# Source node to ATen node mapping:
#   add_4 => add_4
#   item_2 => cat_3
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_8 => view_30
#   matmul_9 => view_33
#   sub_5 => sub_5
# Graph fragment:
#   %bmm_8 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_8]
#   %bmm_9 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_9]
#   %bmm_10 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_10]
#   %bmm_11 : Tensor "f32[4096, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_11]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   return %cat_3
triton_poi_fused_add_stack_sub_view_24 = async_compile.triton('triton_poi_fused_add_stack_sub_view_24', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_stack_sub_view_24', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 524288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_stack_sub_view_24(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x2 = xindex // 8
    x3 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1) + 4*x2), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1) + 4*x2), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1) + 4*x2), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1) + 4*x2), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x3), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/iw/ciwluignvqgcymsvhq7tskezphcnpp34vz3dfa7v5p3u7zxdijgl.py
# Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, matmul_12, matmul_13, sub_6, matmul_14, matmul_15, add_5, item_3, narrow, evens, stack_6], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_4 => add_4
#   add_5 => add_5
#   evens => clone_32
#   item_2 => cat_3, view_40
#   item_3 => cat_4, view_53
#   matmul_10 => view_36
#   matmul_11 => view_39
#   matmul_12 => view_43
#   matmul_13 => view_46
#   matmul_14 => view_49
#   matmul_15 => view_52
#   matmul_8 => view_30
#   matmul_9 => view_33
#   narrow => slice_11
#   stack_6 => cat_6
#   sub_5 => sub_5
#   sub_6 => sub_6
# Graph fragment:
#   %bmm_12 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_12]
#   %bmm_13 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_13]
#   %bmm_14 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_14]
#   %bmm_15 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_15]
#   %view_30 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_8, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_33 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_9, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %sub_5 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_30, %view_33), kwargs = {})
#   %view_36 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_10, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %view_39 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_11, [4, 8, 2, 64, 2, 2]), kwargs = {})
#   %add_4 : Tensor "f32[4, 8, 2, 64, 2, 2][4096, 512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_36, %view_39), kwargs = {})
#   %cat_3 : Tensor "f32[4, 8, 2, 64, 4, 2][8192, 1024, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_5, %add_4], 4), kwargs = {})
#   %view_40 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_3, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_43 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_12, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_46 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_13, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %sub_6 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_43, %view_46), kwargs = {})
#   %view_49 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_14, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_52 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_15, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_5 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_49, %view_52), kwargs = {})
#   %cat_4 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_6, %add_5], 4), kwargs = {})
#   %view_53 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_4, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_11 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_40, 2, 0, 1), kwargs = {})
#   %clone_32 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%slice_11,), kwargs = {})
#   %cat_6 : Tensor "f32[4, 8, 1, 128, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%clone_32, %view_53], 3), kwargs = {})
#   return %buf34
triton_poi_fused_add_cat_slice_stack_sub_view_25 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_25', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_25', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 262144}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_25(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x6 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x5 = xindex // 8
    x4 = xindex // 512
    x7 = (xindex % 512)
    tmp0 = (x6).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x6).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1 + 2*x2) + 4*x5), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x5), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x5), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x5), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x7 + 1024*x4), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/g3/cg3awhmmktdo37vfxy52jpw53rzwe2g66tehj7khqxhqttk57axb.py
# Topologically Sorted Source Nodes: [matmul_12, matmul_13, sub_6, matmul_14, matmul_15, add_5, item_3], Original ATen: [aten.view, aten.sub, aten.add, aten.stack]
# Source node to ATen node mapping:
#   add_5 => add_5
#   item_3 => cat_4
#   matmul_12 => view_43
#   matmul_13 => view_46
#   matmul_14 => view_49
#   matmul_15 => view_52
#   sub_6 => sub_6
# Graph fragment:
#   %bmm_12 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_12]
#   %bmm_13 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_13]
#   %bmm_14 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_14]
#   %bmm_15 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_15]
#   %view_43 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_12, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_46 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_13, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %sub_6 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_43, %view_46), kwargs = {})
#   %view_49 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_14, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_52 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_15, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_5 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_49, %view_52), kwargs = {})
#   %cat_4 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_6, %add_5], 4), kwargs = {})
#   return %cat_4
triton_poi_fused_add_stack_sub_view_26 = async_compile.triton('triton_poi_fused_add_stack_sub_view_26', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 16384}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_stack_sub_view_26', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 262144}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_stack_sub_view_26(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 16384
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x1 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x2 = xindex // 8
    x3 = xindex
    tmp0 = (x1).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x1).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x0 + 2*(x1) + 4*x2), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x0 + 2*(x1) + 4*x2), tmp6, other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1) + 4*x2), tmp12, other=0.0)
    tmp16 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1) + 4*x2), tmp12, other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tl.store(out_ptr0 + (x3), tmp20, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/xk/cxkbsa3ndpkd4jquatq3d67li3bjzbqutbb6fa4pemg4qrtrpoim.py
# Topologically Sorted Source Nodes: [stack_6, both, getitem_35, unbind_12, matmul_20], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both => view_68
#   getitem_35 => slice_14
#   matmul_20 => clone_34
#   stack_6 => view_67
#   unbind_12 => unbind_12
# Graph fragment:
#   %cat_6 : Tensor "f32[4, 8, 1, 128, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_6]
#   %view_67 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_6, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_68 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_67, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_14 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_68, 2, 0, 1), kwargs = {})
#   %unbind_12 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_14, -3), kwargs = {})
#   %clone_34 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_41,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_34
triton_poi_fused_clone_slice_stack_unbind_view_27 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_27', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_27', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_27(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/7q/c7qtnvsqetwsjxxgtp7bcnakwhvb43fetoscn7njxe5eje5cxpe5.py
# Topologically Sorted Source Nodes: [stack_6, both, getitem_35, unbind_12, matmul_21], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both => view_68
#   getitem_35 => slice_14
#   matmul_21 => clone_36
#   stack_6 => view_67
#   unbind_12 => unbind_12
# Graph fragment:
#   %cat_6 : Tensor "f32[4, 8, 1, 128, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_6]
#   %view_67 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_6, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_68 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_67, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_14 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_68, 2, 0, 1), kwargs = {})
#   %unbind_12 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_14, -3), kwargs = {})
#   %clone_36 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_43,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_36
triton_poi_fused_clone_slice_stack_unbind_view_28 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_28', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_28', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_28(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 1024*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ar/carfag3magm66q4w6zlrm7yu35udpattn3uqsy466qadnee43wa3.py
# Topologically Sorted Source Nodes: [stack_6, both, stack_8], Original ATen: [aten.stack, aten.view]
# Source node to ATen node mapping:
#   both => view_68
#   stack_6 => view_67
#   stack_8 => cat_9
# Graph fragment:
#   %cat_6 : Tensor "f32[4, 8, 1, 128, 2, 2, 2][8192, 1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_6]
#   %view_67 : Tensor "f32[4, 8, 1, 2, 64, 2, 2, 2][8192, 1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_6, [4, 8, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_68 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_67, [4, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %cat_9 : Tensor "f32[4, 8, 2, 128, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%cat_8, %view_68], 3), kwargs = {})
#   return %buf45
triton_poi_fused_stack_view_29 = async_compile.triton('triton_poi_fused_stack_view_29', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_stack_view_29', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 393216}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_stack_view_29(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = xindex
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x2), None)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/eo/ceosij75gvrtstdkkulzhdsjvorxuo5ple342pxk3ow7mihi22lm.py
# Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, matmul_20, matmul_21, sub_8, matmul_22, matmul_23, add_7, e_1, narrow_2, evens_1], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_3 => add_3
#   add_7 => add_7
#   e_1 => cat_7, view_81
#   evens_1 => cat_8
#   item_1 => cat_2, view_27
#   matmul_20 => view_71
#   matmul_21 => view_74
#   matmul_22 => view_77
#   matmul_23 => view_80
#   matmul_4 => view_17
#   matmul_5 => view_20
#   matmul_6 => view_23
#   matmul_7 => view_26
#   narrow_2 => slice_15
#   sub_4 => sub_4
#   sub_8 => sub_8
# Graph fragment:
#   %bmm_4 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_4]
#   %bmm_5 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_5]
#   %bmm_6 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_6]
#   %bmm_7 : Tensor "f32[8192, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_7]
#   %bmm_20 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_20]
#   %bmm_21 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_21]
#   %bmm_22 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_22]
#   %bmm_23 : Tensor "f32[2048, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_23]
#   %view_17 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_4, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_20 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_5, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %sub_4 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_17, %view_20), kwargs = {})
#   %view_23 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_6, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %view_26 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_7, [4, 8, 4, 64, 2, 2]), kwargs = {})
#   %add_3 : Tensor "f32[4, 8, 4, 64, 2, 2][8192, 1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_23, %view_26), kwargs = {})
#   %cat_2 : Tensor "f32[4, 8, 4, 64, 4, 2][16384, 2048, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_4, %add_3], 4), kwargs = {})
#   %view_27 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_2, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %view_71 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_20, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_74 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_21, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %sub_8 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_71, %view_74), kwargs = {})
#   %view_77 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_22, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %view_80 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_23, [4, 8, 1, 64, 2, 2]), kwargs = {})
#   %add_7 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_77, %view_80), kwargs = {})
#   %cat_7 : Tensor "f32[4, 8, 1, 64, 4, 2][4096, 512, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_8, %add_7], 4), kwargs = {})
#   %view_81 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][4096, 512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_7, [4, 8, 1, 64, 2, 2, 2]), kwargs = {})
#   %slice_15 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_27, 2, 0, 1), kwargs = {})
#   %cat_8 : Tensor "f32[4, 8, 2, 64, 2, 2, 2][8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_15, %view_81], 2), kwargs = {})
#   return %cat_8
triton_poi_fused_add_cat_slice_stack_sub_view_30 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_30', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 32768}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_30', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 8, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 917504}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_30(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 32768
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 2)
    x7 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x5 = xindex // 1024
    x8 = (xindex % 512)
    x9 = xindex // 512
    tmp0 = (x4).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x4).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x7).to(tl.int32)
    tmp8 = tl.full([1], 0, tl.int64)
    tmp9 = tmp7 >= tmp8
    tmp10 = (x7).to(tl.int64)
    tmp11 = (tmp10).to(tl.int64)
    tmp12 = tl.full([1], 2, tl.int64)
    tmp13 = tmp11 < tmp12
    tmp14 = tmp13 & tmp6
    tmp15 = tl.load(in_ptr0 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp14, other=0.0)
    tmp16 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp14, other=0.0)
    tmp17 = tmp15 - tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp14, tmp17, tmp18)
    tmp20 = tmp7 >= tmp12
    tmp21 = tl.full([1], 4, tl.int64)
    tmp22 = tmp7 < tmp21
    tmp23 = tmp20 & tmp6
    tmp24 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp23, other=0.0)
    tmp25 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 1024*x5), tmp23, other=0.0)
    tmp26 = tmp24 + tmp25
    tmp27 = tl.full(tmp26.shape, 0.0, tmp26.dtype)
    tmp28 = tl.where(tmp23, tmp26, tmp27)
    tmp29 = tl.where(tmp13, tmp19, tmp28)
    tmp30 = tl.full(tmp29.shape, 0.0, tmp29.dtype)
    tmp31 = tl.where(tmp6, tmp29, tmp30)
    tmp32 = tmp0 >= tmp5
    tmp33 = tl.full([1], 2, tl.int64)
    tmp34 = tmp0 < tmp33
    tmp35 = (x7).to(tl.int32)
    tmp36 = tl.full([1], 0, tl.int64)
    tmp37 = tmp35 >= tmp36
    tmp38 = (x7).to(tl.int64)
    tmp39 = (tmp38).to(tl.int64)
    tmp40 = tl.full([1], 2, tl.int64)
    tmp41 = tmp39 < tmp40
    tmp42 = tmp41 & tmp32
    tmp43 = tl.load(in_ptr4 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp42, eviction_policy='evict_last', other=0.0)
    tmp44 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*x5), tmp42, eviction_policy='evict_last', other=0.0)
    tmp45 = tmp43 - tmp44
    tmp46 = tl.full(tmp45.shape, 0.0, tmp45.dtype)
    tmp47 = tl.where(tmp42, tmp45, tmp46)
    tmp48 = tmp35 >= tmp40
    tmp49 = tl.full([1], 4, tl.int64)
    tmp50 = tmp35 < tmp49
    tmp51 = tmp48 & tmp32
    tmp52 = tl.load(in_ptr6 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp51, eviction_policy='evict_last', other=0.0)
    tmp53 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*x5), tmp51, eviction_policy='evict_last', other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tl.where(tmp41, tmp47, tmp56)
    tmp58 = tl.full(tmp57.shape, 0.0, tmp57.dtype)
    tmp59 = tl.where(tmp32, tmp57, tmp58)
    tmp60 = tl.where(tmp6, tmp31, tmp59)
    tl.store(out_ptr0 + (x8 + 1024*x9), tmp60, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/p2/cp2wwjwsuoyrozziwfagvjdacpxgkmuqdvjmak4gregodzx2ndfj.py
# Topologically Sorted Source Nodes: [stack_8, both_1, getitem_41, unbind_14, matmul_24], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_1 => view_83
#   getitem_41 => slice_18
#   matmul_24 => clone_42
#   stack_8 => view_82
#   unbind_14 => unbind_14
# Graph fragment:
#   %cat_9 : Tensor "f32[4, 8, 2, 128, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_9]
#   %view_82 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_9, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_83 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_82, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_18 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_83, 2, 0, 3), kwargs = {})
#   %unbind_14 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_18, -3), kwargs = {})
#   %clone_42 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_49,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_42
triton_poi_fused_clone_slice_stack_unbind_view_31 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_31', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_31', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 294912}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_31(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 192)
    x2 = xindex // 768
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 2048*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ca/ccavehpno3k33xnumghidohnpqbugo3ceqf7okd4qnylkvkxqsdd.py
# Topologically Sorted Source Nodes: [stack_8, both_1, getitem_41, unbind_14, matmul_25], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_1 => view_83
#   getitem_41 => slice_18
#   matmul_25 => clone_44
#   stack_8 => view_82
#   unbind_14 => unbind_14
# Graph fragment:
#   %cat_9 : Tensor "f32[4, 8, 2, 128, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_9]
#   %view_82 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_9, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_83 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_82, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_18 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_83, 2, 0, 3), kwargs = {})
#   %unbind_14 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_18, -3), kwargs = {})
#   %clone_44 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_51,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_44
triton_poi_fused_clone_slice_stack_unbind_view_32 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_32', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_32', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 294912}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_32(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 24576
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 192)
    x2 = xindex // 768
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 2048*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/eq/ceqsmxbofslxbh3i36dl4kwa4a2iv3rxsspfxlwqse3frgf7br3j.py
# Topologically Sorted Source Nodes: [stack_8, both_1, stack_10], Original ATen: [aten.stack, aten.view]
# Source node to ATen node mapping:
#   both_1 => view_83
#   stack_10 => cat_12
#   stack_8 => view_82
# Graph fragment:
#   %cat_9 : Tensor "f32[4, 8, 2, 128, 2, 2, 2][16384, 2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_9]
#   %view_82 : Tensor "f32[4, 8, 2, 2, 64, 2, 2, 2][16384, 2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_9, [4, 8, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_83 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_82, [4, 8, 4, 64, 2, 2, 2]), kwargs = {})
#   %cat_12 : Tensor "f32[4, 8, 4, 128, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%cat_11, %view_83], 3), kwargs = {})
#   return %buf56
triton_poi_fused_stack_view_33 = async_compile.triton('triton_poi_fused_stack_view_33', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_stack_view_33', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 786432}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_stack_view_33(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = xindex
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x2), None)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/4k/c4krqbhvriycwviodctok2c6b4rercmyuxio3jhqf4owwzeknsrc.py
# Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, matmul_24, matmul_25, sub_9, matmul_26, matmul_27, add_8, e_2, narrow_4, evens_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_2 => add_2
#   add_8 => add_8
#   e_2 => cat_10, view_96
#   evens_2 => cat_11
#   item => cat_1, view_14
#   matmul => view_4
#   matmul_1 => view_7
#   matmul_2 => view_10
#   matmul_24 => view_86
#   matmul_25 => view_89
#   matmul_26 => view_92
#   matmul_27 => view_95
#   matmul_3 => view_13
#   narrow_4 => slice_19
#   sub_3 => sub_3
#   sub_9 => sub_9
# Graph fragment:
#   %bmm : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm]
#   %bmm_1 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_1]
#   %bmm_2 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_2]
#   %bmm_3 : Tensor "f32[16384, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_3]
#   %bmm_24 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_24]
#   %bmm_25 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_25]
#   %bmm_26 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_26]
#   %bmm_27 : Tensor "f32[6144, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_27]
#   %view_4 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_7 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_1, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %sub_3 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_4, %view_7), kwargs = {})
#   %view_10 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_2, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %view_13 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_3, [4, 8, 8, 64, 2, 2]), kwargs = {})
#   %add_2 : Tensor "f32[4, 8, 8, 64, 2, 2][16384, 2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_10, %view_13), kwargs = {})
#   %cat_1 : Tensor "f32[4, 8, 8, 64, 4, 2][32768, 4096, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_3, %add_2], 4), kwargs = {})
#   %view_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_1, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %view_86 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_24, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_89 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_25, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %sub_9 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_86, %view_89), kwargs = {})
#   %view_92 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_26, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %view_95 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_27, [4, 8, 3, 64, 2, 2]), kwargs = {})
#   %add_8 : Tensor "f32[4, 8, 3, 64, 2, 2][6144, 768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_92, %view_95), kwargs = {})
#   %cat_10 : Tensor "f32[4, 8, 3, 64, 4, 2][12288, 1536, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_9, %add_8], 4), kwargs = {})
#   %view_96 : Tensor "f32[4, 8, 3, 64, 2, 2, 2][12288, 1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_10, [4, 8, 3, 64, 2, 2, 2]), kwargs = {})
#   %slice_19 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_14, 2, 0, 1), kwargs = {})
#   %cat_11 : Tensor "f32[4, 8, 4, 64, 2, 2, 2][16384, 2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_19, %view_96], 2), kwargs = {})
#   return %cat_11
triton_poi_fused_add_cat_slice_stack_sub_view_34 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_34', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 65536}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'in_ptr4': '*fp32', 'in_ptr5': '*fp32', 'in_ptr6': '*fp32', 'in_ptr7': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_34', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 8, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1966080}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_34(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, in_ptr5, in_ptr6, in_ptr7, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 65536
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 4)
    x7 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x5 = xindex // 2048
    x8 = (xindex % 512)
    x9 = xindex // 512
    tmp0 = (x4).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x4).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = (x7).to(tl.int32)
    tmp8 = tl.full([1], 0, tl.int64)
    tmp9 = tmp7 >= tmp8
    tmp10 = (x7).to(tl.int64)
    tmp11 = (tmp10).to(tl.int64)
    tmp12 = tl.full([1], 2, tl.int64)
    tmp13 = tmp11 < tmp12
    tmp14 = tmp13 & tmp6
    tmp15 = tl.load(in_ptr0 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 2048*x5), tmp14, other=0.0)
    tmp16 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*(x4) + 2048*x5), tmp14, other=0.0)
    tmp17 = tmp15 - tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp14, tmp17, tmp18)
    tmp20 = tmp7 >= tmp12
    tmp21 = tl.full([1], 4, tl.int64)
    tmp22 = tmp7 < tmp21
    tmp23 = tmp20 & tmp6
    tmp24 = tl.load(in_ptr2 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 2048*x5), tmp23, other=0.0)
    tmp25 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*(x4) + 2048*x5), tmp23, other=0.0)
    tmp26 = tmp24 + tmp25
    tmp27 = tl.full(tmp26.shape, 0.0, tmp26.dtype)
    tmp28 = tl.where(tmp23, tmp26, tmp27)
    tmp29 = tl.where(tmp13, tmp19, tmp28)
    tmp30 = tl.full(tmp29.shape, 0.0, tmp29.dtype)
    tmp31 = tl.where(tmp6, tmp29, tmp30)
    tmp32 = tmp0 >= tmp5
    tmp33 = tl.full([1], 4, tl.int64)
    tmp34 = tmp0 < tmp33
    tmp35 = (x7).to(tl.int32)
    tmp36 = tl.full([1], 0, tl.int64)
    tmp37 = tmp35 >= tmp36
    tmp38 = (x7).to(tl.int64)
    tmp39 = (tmp38).to(tl.int64)
    tmp40 = tl.full([1], 2, tl.int64)
    tmp41 = tmp39 < tmp40
    tmp42 = tmp41 & tmp32
    tmp43 = tl.load(in_ptr4 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 768*x5), tmp42, other=0.0)
    tmp44 = tl.load(in_ptr5 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 768*x5), tmp42, other=0.0)
    tmp45 = tmp43 - tmp44
    tmp46 = tl.full(tmp45.shape, 0.0, tmp45.dtype)
    tmp47 = tl.where(tmp42, tmp45, tmp46)
    tmp48 = tmp35 >= tmp40
    tmp49 = tl.full([1], 4, tl.int64)
    tmp50 = tmp35 < tmp49
    tmp51 = tmp48 & tmp32
    tmp52 = tl.load(in_ptr6 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 768*x5), tmp51, other=0.0)
    tmp53 = tl.load(in_ptr7 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 768*x5), tmp51, other=0.0)
    tmp54 = tmp52 + tmp53
    tmp55 = tl.full(tmp54.shape, 0.0, tmp54.dtype)
    tmp56 = tl.where(tmp51, tmp54, tmp55)
    tmp57 = tl.where(tmp41, tmp47, tmp56)
    tmp58 = tl.full(tmp57.shape, 0.0, tmp57.dtype)
    tmp59 = tl.where(tmp32, tmp57, tmp58)
    tmp60 = tl.where(tmp6, tmp31, tmp59)
    tl.store(out_ptr0 + (x8 + 1024*x9), tmp60, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ty/ctyiwxbgnm66g7lpvoi3ggxj4whzwxgmbkazahbsvviccqrghz7h.py
# Topologically Sorted Source Nodes: [stack_10, both_2, getitem_47, unbind_16, matmul_28], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_2 => view_98
#   getitem_47 => slice_22
#   matmul_28 => clone_50
#   stack_10 => view_97
#   unbind_16 => unbind_16
# Graph fragment:
#   %cat_12 : Tensor "f32[4, 8, 4, 128, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_12]
#   %view_97 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_12, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_98 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_97, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_22 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_98, 2, 0, 7), kwargs = {})
#   %unbind_16 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_22, -3), kwargs = {})
#   %clone_50 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_57,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_50
triton_poi_fused_clone_slice_stack_unbind_view_35 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_35', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_35', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 688128}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_35(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 57344
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 448)
    x2 = xindex // 1792
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 4096*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ld/cld5fi7zin5fxvqlmhrybf65ynivea5nad3ltyppw6lgvsjheeut.py
# Topologically Sorted Source Nodes: [stack_10, both_2, getitem_47, unbind_16, matmul_29], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_2 => view_98
#   getitem_47 => slice_22
#   matmul_29 => clone_52
#   stack_10 => view_97
#   unbind_16 => unbind_16
# Graph fragment:
#   %cat_12 : Tensor "f32[4, 8, 4, 128, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_12]
#   %view_97 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_12, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_98 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_97, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %slice_22 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_98, 2, 0, 7), kwargs = {})
#   %unbind_16 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_22, -3), kwargs = {})
#   %clone_52 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_59,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_52
triton_poi_fused_clone_slice_stack_unbind_view_36 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_36', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_36', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 688128}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_36(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 57344
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 448)
    x2 = xindex // 1792
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 4096*x2), None)
    tl.store(out_ptr0 + (x3), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/ky/ckyzsznhulrxywmc7qjaccoe3zzbqmtvnyyutmykomhotedewj4l.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, matmul_28, matmul_29, sub_10, matmul_30, matmul_31, add_9, e_3, narrow_6, evens_3, stack_12], Original ATen: [aten.stack, aten.view, aten.sub, aten.add, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_9 => add_9
#   both_2 => view_98
#   e_3 => cat_13, view_111
#   evens_3 => cat_14
#   matmul_28 => view_101
#   matmul_29 => view_104
#   matmul_30 => view_107
#   matmul_31 => view_110
#   matrices => view
#   matrices_1 => view_1
#   narrow_6 => slice_23
#   stack_10 => view_97
#   stack_12 => cat_15
#   sub_10 => sub_10
# Graph fragment:
#   %cat_12 : Tensor "f32[4, 8, 4, 128, 2, 2, 2][32768, 4096, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_12]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %view_97 : Tensor "f32[4, 8, 4, 2, 64, 2, 2, 2][32768, 4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_12, [4, 8, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_98 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_97, [4, 8, 8, 64, 2, 2, 2]), kwargs = {})
#   %view_101 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_28, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_104 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_29, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %sub_10 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_101, %view_104), kwargs = {})
#   %view_107 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_30, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_110 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_31, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_9 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_107, %view_110), kwargs = {})
#   %cat_13 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_10, %add_9], 4), kwargs = {})
#   %view_111 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_13, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_23 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 0, 1), kwargs = {})
#   %cat_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_23, %view_111], 2), kwargs = {})
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%cat_14, %view_98], 3), kwargs = {})
#   return %buf67
triton_poi_fused_add_cat_slice_stack_sub_view_37 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_37', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_37', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1572864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_37(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = xindex
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x2), None)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/d7/cd7ctluwxixqtienpwaqiubcghti3bkna5b6frbisw6ztu4sl3ej.py
# Topologically Sorted Source Nodes: [matrices, matrices_1, matmul_28, matmul_29, sub_10, matmul_30, matmul_31, add_9, e_3, narrow_6, evens_3], Original ATen: [aten.stack, aten.view, aten.sub, aten.add, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_9 => add_9
#   e_3 => cat_13, view_111
#   evens_3 => cat_14
#   matmul_28 => view_101
#   matmul_29 => view_104
#   matmul_30 => view_107
#   matmul_31 => view_110
#   matrices => view
#   matrices_1 => view_1
#   narrow_6 => slice_23
#   sub_10 => sub_10
# Graph fragment:
#   %cat : Tensor "f32[4, 128, 64, 4, 2][65536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat]
#   %bmm_28 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_28]
#   %bmm_29 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_29]
#   %bmm_30 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_30]
#   %bmm_31 : Tensor "f32[14336, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_31]
#   %view : Tensor "f32[4, 128, 64, 2, 2, 2][65536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat, [4, 128, 64, 2, 2, 2]), kwargs = {})
#   %view_1 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.reshape.default](args = (%view, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %view_101 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_28, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_104 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_29, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %sub_10 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_101, %view_104), kwargs = {})
#   %view_107 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_30, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %view_110 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_31, [4, 8, 7, 64, 2, 2]), kwargs = {})
#   %add_9 : Tensor "f32[4, 8, 7, 64, 2, 2][14336, 1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_107, %view_110), kwargs = {})
#   %cat_13 : Tensor "f32[4, 8, 7, 64, 4, 2][28672, 3584, 512, 8, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_10, %add_9], 4), kwargs = {})
#   %view_111 : Tensor "f32[4, 8, 7, 64, 2, 2, 2][28672, 3584, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_13, [4, 8, 7, 64, 2, 2, 2]), kwargs = {})
#   %slice_23 : Tensor "f32[4, 8, 1, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_1, 2, 0, 1), kwargs = {})
#   %cat_14 : Tensor "f32[4, 8, 8, 64, 2, 2, 2][32768, 4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_23, %view_111], 2), kwargs = {})
#   return %cat_14
triton_poi_fused_add_cat_slice_stack_sub_view_38 = async_compile.triton('triton_poi_fused_add_cat_slice_stack_sub_view_38', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_slice_stack_sub_view_38', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 2031616}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_slice_stack_sub_view_38(in_ptr0, in_ptr1, in_ptr2, in_ptr3, in_ptr4, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x4 = ((xindex // 512) % 8)
    x5 = xindex // 4096
    x6 = (xindex % 512)
    x8 = ((xindex // 2) % 4)
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x2 = ((xindex // 4) % 2)
    x3 = ((xindex // 8) % 64)
    x9 = xindex // 512
    tmp0 = (x4).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x4).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x6 + 8192*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tmp0 >= tmp5
    tmp9 = tl.full([1], 8, tl.int64)
    tmp10 = tmp0 < tmp9
    tmp11 = (x8).to(tl.int32)
    tmp12 = tl.full([1], 0, tl.int64)
    tmp13 = tmp11 >= tmp12
    tmp14 = (x8).to(tl.int64)
    tmp15 = (tmp14).to(tl.int64)
    tmp16 = tl.full([1], 2, tl.int64)
    tmp17 = tmp15 < tmp16
    tmp18 = tmp17 & tmp8
    tmp19 = tl.load(in_ptr1 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp18, other=0.0)
    tmp20 = tl.load(in_ptr2 + (x0 + 2*(x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp18, other=0.0)
    tmp21 = tmp19 - tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp18, tmp21, tmp22)
    tmp24 = tmp11 >= tmp16
    tmp25 = tl.full([1], 4, tl.int64)
    tmp26 = tmp11 < tmp25
    tmp27 = tmp24 & tmp8
    tmp28 = tl.load(in_ptr3 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp27, other=0.0)
    tmp29 = tl.load(in_ptr4 + (x0 + 2*((-2) + x1 + 2*x2) + 4*x3 + 256*((-1) + x4) + 1792*x5), tmp27, other=0.0)
    tmp30 = tmp28 + tmp29
    tmp31 = tl.full(tmp30.shape, 0.0, tmp30.dtype)
    tmp32 = tl.where(tmp27, tmp30, tmp31)
    tmp33 = tl.where(tmp17, tmp23, tmp32)
    tmp34 = tl.full(tmp33.shape, 0.0, tmp33.dtype)
    tmp35 = tl.where(tmp8, tmp33, tmp34)
    tmp36 = tl.where(tmp6, tmp7, tmp35)
    tl.store(out_ptr0 + (x6 + 1024*x9), tmp36, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/gv/cgvlty5wnqqdevatr7iee3g7x3plqa2bt7353ahide477oerwbzy.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, square, sum_1], Original ATen: [aten.stack, aten.view, aten.select, aten.pow, aten.sum]
# Source node to ATen node mapping:
#   both_3 => view_113
#   getitem_52 => select_2
#   square => pow_1
#   stack_12 => view_112
#   sum_1 => sum_1
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %pow_1 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_2, 2), kwargs = {})
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_1, [-3, -2, -1], True), kwargs = {})
#   return %sum_1
triton_per_fused_pow_select_stack_sum_view_39 = async_compile.triton('triton_per_fused_pow_select_stack_sum_view_39', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.persistent_reduction(
    size_hints={'x': 2048, 'r0_': 8},
    reduction_hint=ReductionHint.DEFAULT,
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_pow_select_stack_sum_view_39', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 16384, 'r0_': 65536}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_pow_select_stack_sum_view_39(in_ptr0, out_ptr0, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index
    x0 = (xindex % 64)
    x1 = xindex // 64
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (7680 + r0_2 + 8*x0 + 8192*x1), r0_mask & xmask, eviction_policy='evict_first', other=0.0)
    tmp1 = tmp0 * tmp0
    tmp2 = tl.broadcast_to(tmp1, [XBLOCK, R0_BLOCK])
    tmp4 = tl.where(r0_mask & xmask, tmp2, 0)
    tmp5 = tl.sum(tmp4, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/yc/cycjtab2r23q6ou3ztatyzzri2rvqcgyc3iwjpyjfvxn5bk3hzoj.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_83, unbind_27, matmul_52, matmul_53], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_3 => view_113
#   clamp_min => clamp_min
#   ends => div
#   getitem_52 => select_2
#   getitem_83 => slice_39
#   matmul_52 => clone_90
#   matmul_53 => clone_92
#   sqrt => sqrt
#   stack_12 => view_112
#   unbind_27 => unbind_27
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %slice_39 : Tensor "f32[4, 3, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div, 1, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_27 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_39, -3), kwargs = {})
#   %clone_90 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_104,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_92 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_106,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_90,%clone_92
triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_40 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_40', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_40', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 76800}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_40(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 3072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = ((xindex // 256) % 3)
    x3 = xindex // 768
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (24064 + x0 + 8*x1 + 16384*x2 + 65536*x3), xmask)
    tmp1 = tl.load(in_ptr1 + (128 + x1 + 128*x2 + 512*x3), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (24068 + x0 + 8*x1 + 16384*x2 + 65536*x3), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x4), tmp5, xmask)
    tl.store(out_ptr1 + (x4), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/nc/cncyc3ui6jitb6pxnvac3vmmwl5goyy7gpjr36xwhihkwngnv5ox.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, unbind_17, matmul_32, matmul_33], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_3 => view_113
#   clamp_min => clamp_min
#   ends => div
#   getitem_52 => select_2
#   getitem_53 => slice_25
#   matmul_32 => clone_57
#   matmul_33 => clone_59
#   sqrt => sqrt
#   stack_12 => view_112
#   unbind_17 => unbind_17
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %slice_25 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_17 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_25, -3), kwargs = {})
#   %clone_57 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_64,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_59 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_66,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_57,%clone_59
triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_41 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_41', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_41', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 102400}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_41(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (15872 + x0 + 8*x1 + 16384*x2), None)
    tmp1 = tl.load(in_ptr1 + (64 + x1 + 128*x2), None, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (15876 + x0 + 8*x1 + 16384*x2), None)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, None)
    tl.store(out_ptr1 + (x3), tmp7, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/xm/cxmm2ehg3pfgzezw2hnyl4cq5uqvmjwhikb7klplzq3wdqjarhn2.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_54, unbind_18, matmul_32, matmul_33], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_3 => view_113
#   clamp_min => clamp_min
#   ends => div
#   getitem_52 => select_2
#   getitem_54 => slice_26
#   matmul_32 => clone_58
#   matmul_33 => clone_60
#   sqrt => sqrt
#   stack_12 => view_112
#   unbind_18 => unbind_18
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %slice_26 : Tensor "f32[4, 4, 64, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div, 1, 0, 7, 2), kwargs = {})
#   %unbind_18 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_26, -3), kwargs = {})
#   %clone_58 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_65,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_60 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_67,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_58,%clone_60
triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_42 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_42', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_42', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 102400}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_42(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (7680 + x0 + 8*x1 + 16384*x2), None)
    tmp1 = tl.load(in_ptr1 + (x1 + 128*x2), None, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (7684 + x0 + 8*x1 + 16384*x2), None)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, None)
    tl.store(out_ptr1 + (x3), tmp7, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/u4/cu46kvustrbntbzuhrie6zusm6isbbzf3i6bxz4emqztyb5y4xnm.py
# Topologically Sorted Source Nodes: [matmul_32, matmul_33, sub_11, matmul_34, matmul_35, add_10, stack_13, square_1, sum_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
# Source node to ATen node mapping:
#   add_10 => add_10
#   matmul_32 => view_116
#   matmul_33 => view_119
#   matmul_34 => view_122
#   matmul_35 => view_125
#   square_1 => pow_2
#   stack_13 => cat_16, view_126
#   sub_11 => sub_11
#   sum_2 => sum_2
# Graph fragment:
#   %bmm_32 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_32]
#   %bmm_33 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_33]
#   %bmm_34 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_34]
#   %bmm_35 : Tensor "f32[1024, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_35]
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %view_116 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_32, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_119 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_33, [4, 4, 64, 2, 2]), kwargs = {})
#   %sub_11 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_116, %view_119), kwargs = {})
#   %view_122 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_34, [4, 4, 64, 2, 2]), kwargs = {})
#   %view_125 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_35, [4, 4, 64, 2, 2]), kwargs = {})
#   %add_10 : Tensor "f32[4, 4, 64, 2, 2][1024, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_122, %view_125), kwargs = {})
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_11, %add_10], 3), kwargs = {})
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %pow_2 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_126, 2), kwargs = {})
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_2, [-3, -2, -1], True), kwargs = {})
#   return %cat_16,%sum_2
triton_per_fused_add_pow_stack_sub_sum_view_43 = async_compile.triton('triton_per_fused_add_pow_stack_sub_sum_view_43', '''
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
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_pow_stack_sub_sum_view_43', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 2, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 8192, 'r0_': 163840}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_pow_stack_sub_sum_view_43(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index // 2
    r0_1 = (r0_index % 2)
    x0 = xindex
    r0_3 = r0_index
    tmp0 = (r0_2).to(tl.int32)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (r0_2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1, 1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp8 = tl.load(in_ptr1 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1, 1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr3 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tmp20 * tmp20
    tmp22 = tl.broadcast_to(tmp21, [XBLOCK, R0_BLOCK])
    tmp24 = tl.where(r0_mask & xmask, tmp22, 0)
    tmp25 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (r0_3 + 8*x0), tmp20, r0_mask & xmask)
    tl.store(out_ptr1 + (x0), tmp25, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/wd/cwdfj53oozmqkgi36lrydn5mapvnaaexzt4q3jl76rspg4frqwfd.py
# Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_77, unbind_25, matmul_48, matmul_49], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   clamp_min_1 => clamp_min_1
#   getitem_77 => slice_35
#   item_4 => div_1
#   matmul_48 => clone_82
#   matmul_49 => clone_84
#   sqrt_1 => sqrt_1
#   stack_13 => view_126
#   unbind_25 => unbind_25
# Graph fragment:
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_2]
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %slice_35 : Tensor "f32[4, 1, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_1, 1, 2, 9223372036854775807, 2), kwargs = {})
#   %unbind_25 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_35, -3), kwargs = {})
#   %clone_82 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_96,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_84 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_98,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_82,%clone_84
triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_44 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_44', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_44', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 25600}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_44(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (1024 + x0 + 8*x1 + 2048*x2), xmask)
    tmp1 = tl.load(in_ptr1 + (128 + x1 + 256*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (1028 + x0 + 8*x1 + 2048*x2), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
    tl.store(out_ptr1 + (x3), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/af/caf7h2tjyfyg6m6qcw2twekfq77lfexakrn2zmcdiiwsbshxd3ac.py
# Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, unbind_19, matmul_36, matmul_37], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   clamp_min_1 => clamp_min_1
#   getitem_59 => slice_27
#   item_4 => div_1
#   matmul_36 => clone_65
#   matmul_37 => clone_67
#   sqrt_1 => sqrt_1
#   stack_13 => view_126
#   unbind_19 => unbind_19
# Graph fragment:
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_2]
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %slice_27 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_1, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_19 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_27, -3), kwargs = {})
#   %clone_65 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_72,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_67 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_74,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_65,%clone_67
triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_45 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_45', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 2048}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_45', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 51200}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_45(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 2048
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x0 + 8*x1 + 1024*x2), xmask)
    tmp1 = tl.load(in_ptr1 + (64 + x1 + 128*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (516 + x0 + 8*x1 + 1024*x2), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
    tl.store(out_ptr1 + (x3), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/iz/cizecszbuol62xp5zfzaiikqdpb3s5ucgexkr4fobpaprwymyu3s.py
# Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_60, unbind_20, matmul_36, matmul_37], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   clamp_min_1 => clamp_min_1
#   getitem_60 => slice_28
#   item_4 => div_1
#   matmul_36 => clone_66
#   matmul_37 => clone_68
#   sqrt_1 => sqrt_1
#   stack_13 => view_126
#   unbind_20 => unbind_20
# Graph fragment:
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_2]
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %slice_28 : Tensor "f32[4, 2, 64, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_1, 1, 0, 3, 2), kwargs = {})
#   %unbind_20 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_28, -3), kwargs = {})
#   %clone_66 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_73,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_68 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_75,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_66,%clone_68
triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_46 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_46', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 2048}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_46', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 51200}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_46(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 2048
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 1024*x2), xmask)
    tmp1 = tl.load(in_ptr1 + (x1 + 128*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 1024*x2), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
    tl.store(out_ptr1 + (x3), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/5p/c5pppxwlom4z25gd4gxcgyn37e6xp7rcnifv2k7dgtusqcelh6bw.py
# Topologically Sorted Source Nodes: [matmul_36, matmul_37, sub_12, matmul_38, matmul_39, add_11, stack_14, square_2, sum_3, clamp_min_2, sqrt_2, item_5, div_46], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div]
# Source node to ATen node mapping:
#   add_11 => add_11
#   clamp_min_2 => clamp_min_2
#   div_46 => div_46
#   item_5 => div_2
#   matmul_36 => view_129
#   matmul_37 => view_132
#   matmul_38 => view_135
#   matmul_39 => view_138
#   sqrt_2 => sqrt_2
#   square_2 => pow_3
#   stack_14 => cat_17, view_139
#   sub_12 => sub_12
#   sum_3 => sum_3
# Graph fragment:
#   %bmm_36 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_36]
#   %bmm_37 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_37]
#   %bmm_38 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_38]
#   %bmm_39 : Tensor "f32[512, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_39]
#   %cat_17 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_17]
#   %sum_3 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_3]
#   %div_2 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=div_2]
#   %view_129 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_36, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_132 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_37, [4, 2, 64, 2, 2]), kwargs = {})
#   %sub_12 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_129, %view_132), kwargs = {})
#   %view_135 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_38, [4, 2, 64, 2, 2]), kwargs = {})
#   %view_138 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_39, [4, 2, 64, 2, 2]), kwargs = {})
#   %add_11 : Tensor "f32[4, 2, 64, 2, 2][512, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_135, %view_138), kwargs = {})
#   %cat_17 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_12, %add_11], 3), kwargs = {})
#   %view_139 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_17, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %pow_3 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_139, 2), kwargs = {})
#   %sum_3 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_3, [-3, -2, -1], True), kwargs = {})
#   %clamp_min_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_3, 1e-38), kwargs = {})
#   %sqrt_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_2,), kwargs = {})
#   %div_2 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_139, %sqrt_2), kwargs = {})
#   %div_46 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_2, %sqrt_2), kwargs = {})
#   return %cat_17,%sum_3,%div_2,%div_46
triton_per_fused_add_clamp_min_div_pow_sqrt_stack_sub_sum_view_47 = async_compile.triton('triton_per_fused_add_clamp_min_div_pow_sqrt_stack_sub_sum_view_47', '''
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
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_clamp_min_div_pow_sqrt_stack_sub_sum_view_47', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 4, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 4096, 'r0_': 147456}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_clamp_min_div_pow_sqrt_stack_sub_sum_view_47(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, out_ptr2, out_ptr3, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index // 2
    r0_1 = (r0_index % 2)
    x0 = xindex
    r0_3 = r0_index
    tmp0 = (r0_2).to(tl.int32)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (r0_2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1, 1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp8 = tl.load(in_ptr1 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1, 1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr3 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tmp20 * tmp20
    tmp22 = tl.broadcast_to(tmp21, [XBLOCK, R0_BLOCK])
    tmp24 = tl.where(r0_mask & xmask, tmp22, 0)
    tmp25 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tmp26 = tl.full([1, 1], 1e-38, tl.float32)
    tmp27 = tl.maximum(tmp25, tmp26, tl.PropagateNan.ALL)
    tmp28 = tl.sqrt_rn(tmp27)
    tmp29 = (tmp20 / tmp28)
    tmp30 = (tmp29 / tmp28)
    tl.store(out_ptr0 + (r0_3 + 8*x0), tmp20, r0_mask & xmask)
    tl.store(out_ptr2 + (r0_3 + 8*x0), tmp29, r0_mask & xmask)
    tl.store(out_ptr3 + (r0_3 + 8*x0), tmp30, r0_mask & xmask)
    tl.store(out_ptr1 + (x0), tmp25, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/w4/cw4ebadum2ix5v24wq4vnrbwibaldderz5yddlogqdl7giehfd3q.py
# Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, unbind_21, matmul_40, matmul_41], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   clamp_min_2 => clamp_min_2
#   getitem_65 => slice_29
#   item_5 => div_2
#   matmul_40 => clone_73
#   matmul_41 => clone_75
#   sqrt_2 => sqrt_2
#   stack_14 => view_139
#   unbind_21 => unbind_21
# Graph fragment:
#   %cat_17 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_17]
#   %sum_3 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_3]
#   %view_139 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_17, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_3, 1e-38), kwargs = {})
#   %sqrt_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_2,), kwargs = {})
#   %div_2 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_139, %sqrt_2), kwargs = {})
#   %slice_29 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_2, 1, 1, 9223372036854775807, 2), kwargs = {})
#   %unbind_21 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_29, -3), kwargs = {})
#   %clone_73 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_80,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_75 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_82,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_73,%clone_75
triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_48 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_48', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_48', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 25600}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_48(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (512 + x0 + 8*x1 + 1024*x2), xmask)
    tmp1 = tl.load(in_ptr1 + (64 + x1 + 128*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (516 + x0 + 8*x1 + 1024*x2), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
    tl.store(out_ptr1 + (x3), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/wx/cwxmi3qocy2ek3oyvk32y4eftsou7n6xebdf3i3x4ounm44tbyb5.py
# Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_66, unbind_22, matmul_40, matmul_41], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   clamp_min_2 => clamp_min_2
#   getitem_66 => slice_30
#   item_5 => div_2
#   matmul_40 => clone_74
#   matmul_41 => clone_76
#   sqrt_2 => sqrt_2
#   stack_14 => view_139
#   unbind_22 => unbind_22
# Graph fragment:
#   %cat_17 : Tensor "f32[4, 2, 64, 4, 2][1024, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_17]
#   %sum_3 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_3]
#   %view_139 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_17, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_3, 1e-38), kwargs = {})
#   %sqrt_2 : Tensor "f32[4, 2, 64, 1, 1, 1][128, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_2,), kwargs = {})
#   %div_2 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=5] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_139, %sqrt_2), kwargs = {})
#   %slice_30 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_2, 1, 0, 1, 2), kwargs = {})
#   %unbind_22 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_30, -3), kwargs = {})
#   %clone_74 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_81,), kwargs = {memory_format: torch.contiguous_format})
#   %clone_76 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_83,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_74,%clone_76
triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_49 = async_compile.triton('triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_49', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 1024}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_49', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 3, 'num_store': 2, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 25600}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_49(in_ptr0, in_ptr1, out_ptr0, out_ptr1, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 1024*x2), xmask)
    tmp1 = tl.load(in_ptr1 + (x1 + 128*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 1024*x2), xmask)
    tmp2 = tl.full([1], 1e-38, tl.float32)
    tmp3 = tl.maximum(tmp1, tmp2, tl.PropagateNan.ALL)
    tmp4 = tl.sqrt_rn(tmp3)
    tmp5 = (tmp0 / tmp4)
    tmp7 = (tmp6 / tmp4)
    tl.store(out_ptr0 + (x3), tmp5, xmask)
    tl.store(out_ptr1 + (x3), tmp7, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/zc/czcmovn2fnegifn6mli6wcsl7gcj6cptjhb7j43yvuvew7nzxevy.py
# Topologically Sorted Source Nodes: [narrow_8, evens_4], Original ATen: [aten.slice, aten.cat]
# Source node to ATen node mapping:
#   evens_4 => clone_81
#   narrow_8 => slice_33
# Graph fragment:
#   %div_2 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=div_2]
#   %slice_33 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_2, 1, 0, 1), kwargs = {})
#   %clone_81 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%slice_33,), kwargs = {})
#   return %clone_81
triton_poi_fused_cat_slice_50 = async_compile.triton('triton_poi_fused_cat_slice_50', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_slice_50', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 24576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_slice_50(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 2048
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x0 + 1024*x1), xmask)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/lf/clfixdpk7i2grhyltnl44xlhhzuohluqkqsk2pzynmwx6v42sxj4.py
# Topologically Sorted Source Nodes: [matmul_40, matmul_41, sub_13, matmul_42, matmul_43, add_12, stack_15, square_3, sum_4, clamp_min_3, sqrt_3, item_6, narrow_8, evens_4, stack_17, div_42], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   add_12 => add_12
#   clamp_min_3 => clamp_min_3
#   div_42 => div_42
#   evens_4 => clone_81
#   item_6 => div_3
#   matmul_40 => view_142
#   matmul_41 => view_145
#   matmul_42 => view_148
#   matmul_43 => view_151
#   narrow_8 => slice_33
#   sqrt_3 => sqrt_3
#   square_3 => pow_4
#   stack_15 => cat_18, view_152
#   stack_17 => cat_20
#   sub_13 => sub_13
#   sum_4 => sum_4
# Graph fragment:
#   %bmm_40 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_40]
#   %bmm_41 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_41]
#   %bmm_42 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_42]
#   %bmm_43 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_43]
#   %cat_18 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_18]
#   %sum_4 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_4]
#   %div_3 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=div_3]
#   %view_142 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_40, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_145 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_41, [4, 1, 64, 2, 2]), kwargs = {})
#   %sub_13 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_142, %view_145), kwargs = {})
#   %view_148 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_42, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_151 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_43, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_12 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_148, %view_151), kwargs = {})
#   %cat_18 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_13, %add_12], 3), kwargs = {})
#   %view_152 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_18, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %pow_4 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_152, 2), kwargs = {})
#   %sum_4 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_4, [-3, -2, -1], True), kwargs = {})
#   %clamp_min_3 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_4, 1e-38), kwargs = {})
#   %sqrt_3 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_3,), kwargs = {})
#   %div_3 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_152, %sqrt_3), kwargs = {})
#   %slice_33 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_2, 1, 0, 1), kwargs = {})
#   %clone_81 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%slice_33,), kwargs = {})
#   %cat_20 : Tensor "f32[4, 1, 128, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%clone_81, %div_3], 2), kwargs = {})
#   %div_42 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%div_3, %sqrt_3), kwargs = {})
#   return %cat_18,%sum_4,%div_3,%div_42,%buf117
triton_per_fused_add_cat_clamp_min_div_pow_slice_sqrt_stack_sub_sum_view_51 = async_compile.triton('triton_per_fused_add_cat_clamp_min_div_pow_slice_sqrt_stack_sub_sum_view_51', '''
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
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'out_ptr2': '*fp32', 'out_ptr3': '*fp32', 'out_ptr4': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]], (7,): [['tt.divisibility', 16]], (8,): [['tt.divisibility', 16]], (9,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_cat_clamp_min_div_pow_slice_sqrt_stack_sub_sum_view_51', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 5, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 2048, 'r0_': 90112}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_cat_clamp_min_div_pow_slice_sqrt_stack_sub_sum_view_51(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, out_ptr2, out_ptr3, out_ptr4, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index // 2
    r0_1 = (r0_index % 2)
    x0 = xindex
    r0_3 = r0_index
    x4 = (xindex % 64)
    x5 = xindex // 64
    tmp0 = (r0_2).to(tl.int32)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (r0_2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1, 1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp8 = tl.load(in_ptr1 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1, 1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr3 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tmp20 * tmp20
    tmp22 = tl.broadcast_to(tmp21, [XBLOCK, R0_BLOCK])
    tmp24 = tl.where(r0_mask & xmask, tmp22, 0)
    tmp25 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tmp26 = tl.full([1, 1], 1e-38, tl.float32)
    tmp27 = tl.maximum(tmp25, tmp26, tl.PropagateNan.ALL)
    tmp28 = tl.sqrt_rn(tmp27)
    tmp29 = (tmp20 / tmp28)
    tmp30 = (tmp29 / tmp28)
    tl.store(out_ptr0 + (r0_3 + 8*x0), tmp20, r0_mask & xmask)
    tl.store(out_ptr2 + (r0_3 + 8*x0), tmp29, r0_mask & xmask)
    tl.store(out_ptr3 + (r0_3 + 8*x0), tmp30, r0_mask & xmask)
    tl.store(out_ptr4 + (r0_3 + 8*x4 + 1024*x5), tmp29, r0_mask & xmask)
    tl.store(out_ptr1 + (x0), tmp25, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/4m/c4msxcdj2rufkjx5f7ldgjdh3ma7w2q5avqnmpqzwywkow4pna6c.py
# Topologically Sorted Source Nodes: [stack_17, both_4, getitem_78, unbind_26, matmul_48], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_4 => view_167
#   getitem_78 => slice_36
#   matmul_48 => clone_83
#   stack_17 => view_166
#   unbind_26 => unbind_26
# Graph fragment:
#   %cat_20 : Tensor "f32[4, 1, 128, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_20]
#   %view_166 : Tensor "f32[4, 1, 2, 64, 2, 2, 2][1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_20, [4, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_167 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_166, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_36 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_167, 1, 0, 1), kwargs = {})
#   %unbind_26 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_36, -3), kwargs = {})
#   %clone_83 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_97,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_83
triton_poi_fused_clone_slice_stack_unbind_view_52 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_52', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_52', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 12288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_52(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 1024*x2), xmask)
    tl.store(out_ptr0 + (x3), tmp0, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/3o/c3oihwckvezx7tkwv2omld2ota5fmmiqylz3wfjmvn4bzxit72jf.py
# Topologically Sorted Source Nodes: [stack_17, both_4, getitem_78, unbind_26, matmul_49], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_4 => view_167
#   getitem_78 => slice_36
#   matmul_49 => clone_85
#   stack_17 => view_166
#   unbind_26 => unbind_26
# Graph fragment:
#   %cat_20 : Tensor "f32[4, 1, 128, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_20]
#   %view_166 : Tensor "f32[4, 1, 2, 64, 2, 2, 2][1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_20, [4, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_167 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_166, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %slice_36 : Tensor "f32[4, 1, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_167, 1, 0, 1), kwargs = {})
#   %unbind_26 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_36, -3), kwargs = {})
#   %clone_85 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_99,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_85
triton_poi_fused_clone_slice_stack_unbind_view_53 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_53', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_53', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 12288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_53(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 64)
    x2 = xindex // 256
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 1024*x2), xmask)
    tl.store(out_ptr0 + (x3), tmp0, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/u2/cu2p5dwawbnxvvsucfc2of5dekv2xmk7xfya6zvw7ah4zgjmetck.py
# Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, stack_18, clamp_min_5, sqrt_5, e_5, narrow_10, evens_5, stack_19], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   both_4 => view_167
#   clamp_min_1 => clamp_min_1
#   clamp_min_5 => clamp_min_5
#   e_5 => div_5
#   evens_5 => cat_22
#   item_4 => div_1
#   narrow_10 => slice_37
#   sqrt_1 => sqrt_1
#   sqrt_5 => sqrt_5
#   stack_13 => view_126
#   stack_17 => view_166
#   stack_18 => view_180
#   stack_19 => cat_23
# Graph fragment:
#   %cat_20 : Tensor "f32[4, 1, 128, 2, 2, 2][1024, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_20]
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %view_166 : Tensor "f32[4, 1, 2, 64, 2, 2, 2][1024, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_20, [4, 1, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_167 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_166, [4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_180 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_21, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_6, 1e-38), kwargs = {})
#   %sqrt_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_5,), kwargs = {})
#   %div_5 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_180, %sqrt_5), kwargs = {})
#   %slice_37 : Tensor "f32[4, 1, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_1, 1, 0, 1), kwargs = {})
#   %cat_22 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_37, %div_5], 1), kwargs = {})
#   %cat_23 : Tensor "f32[4, 2, 128, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%cat_22, %view_167], 2), kwargs = {})
#   return %buf130
triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_view_54 = async_compile.triton('triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_view_54', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_view_54', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 49152}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_view_54(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = xindex
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x2), None)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/sd/csdrgkrpqsu2su4chg3yn4zha57vfm5gvyxcx3aev752uc53lo56.py
# Topologically Sorted Source Nodes: [matmul_48, matmul_49, sub_15, matmul_50, matmul_51, add_14, stack_18, square_5, sum_6], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
# Source node to ATen node mapping:
#   add_14 => add_14
#   matmul_48 => view_170
#   matmul_49 => view_173
#   matmul_50 => view_176
#   matmul_51 => view_179
#   square_5 => pow_6
#   stack_18 => cat_21, view_180
#   sub_15 => sub_15
#   sum_6 => sum_6
# Graph fragment:
#   %bmm_48 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_48]
#   %bmm_49 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_49]
#   %bmm_50 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_50]
#   %bmm_51 : Tensor "f32[256, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_51]
#   %cat_21 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_21]
#   %view_170 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_48, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_173 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_49, [4, 1, 64, 2, 2]), kwargs = {})
#   %sub_15 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_170, %view_173), kwargs = {})
#   %view_176 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_50, [4, 1, 64, 2, 2]), kwargs = {})
#   %view_179 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_51, [4, 1, 64, 2, 2]), kwargs = {})
#   %add_14 : Tensor "f32[4, 1, 64, 2, 2][256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_176, %view_179), kwargs = {})
#   %cat_21 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_15, %add_14], 3), kwargs = {})
#   %view_180 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_21, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %pow_6 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_180, 2), kwargs = {})
#   %sum_6 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_6, [-3, -2, -1], True), kwargs = {})
#   return %cat_21,%sum_6
triton_per_fused_add_pow_stack_sub_sum_view_55 = async_compile.triton('triton_per_fused_add_pow_stack_sub_sum_view_55', '''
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
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_pow_stack_sub_sum_view_55', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 2, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 2048, 'r0_': 40960}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_pow_stack_sub_sum_view_55(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index // 2
    r0_1 = (r0_index % 2)
    x0 = xindex
    r0_3 = r0_index
    tmp0 = (r0_2).to(tl.int32)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (r0_2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1, 1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp8 = tl.load(in_ptr1 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1, 1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr3 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tmp20 * tmp20
    tmp22 = tl.broadcast_to(tmp21, [XBLOCK, R0_BLOCK])
    tmp24 = tl.where(r0_mask & xmask, tmp22, 0)
    tmp25 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (r0_3 + 8*x0), tmp20, r0_mask & xmask)
    tl.store(out_ptr1 + (x0), tmp25, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/kh/ckhzuqyri4uxyso2bkjeoeronfvwuyyftnn7njb3p2punmwftlme.py
# Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_18, clamp_min_5, sqrt_5, e_5, narrow_10, evens_5], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   clamp_min_1 => clamp_min_1
#   clamp_min_5 => clamp_min_5
#   e_5 => div_5
#   evens_5 => cat_22
#   item_4 => div_1
#   narrow_10 => slice_37
#   sqrt_1 => sqrt_1
#   sqrt_5 => sqrt_5
#   stack_13 => view_126
#   stack_18 => view_180
# Graph fragment:
#   %cat_16 : Tensor "f32[4, 4, 64, 4, 2][2048, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_16]
#   %sum_2 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_2]
#   %cat_21 : Tensor "f32[4, 1, 64, 4, 2][512, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_21]
#   %sum_6 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_6]
#   %view_126 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_16, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_2, 1e-38), kwargs = {})
#   %sqrt_1 : Tensor "f32[4, 4, 64, 1, 1, 1][256, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_1,), kwargs = {})
#   %div_1 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_126, %sqrt_1), kwargs = {})
#   %view_180 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_21, [4, 1, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_6, 1e-38), kwargs = {})
#   %sqrt_5 : Tensor "f32[4, 1, 64, 1, 1, 1][64, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_5,), kwargs = {})
#   %div_5 : Tensor "f32[4, 1, 64, 2, 2, 2][512, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_180, %sqrt_5), kwargs = {})
#   %slice_37 : Tensor "f32[4, 1, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div_1, 1, 0, 1), kwargs = {})
#   %cat_22 : Tensor "f32[4, 2, 64, 2, 2, 2][1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_37, %div_5], 1), kwargs = {})
#   return %cat_22
triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_56 = async_compile.triton('triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_56', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 4096}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_56', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 60416}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_56(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 4096
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = ((xindex // 512) % 2)
    x3 = xindex // 1024
    x4 = (xindex % 512)
    x1 = ((xindex // 8) % 64)
    x5 = xindex // 512
    tmp0 = (x2).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x4 + 512*(x2) + 2048*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x1 + 64*(x2) + 256*x3), tmp6, eviction_policy='evict_last', other=0.0)
    tmp9 = tl.full([1], 1e-38, tl.float32)
    tmp10 = tl.maximum(tmp8, tmp9, tl.PropagateNan.ALL)
    tmp11 = tl.sqrt_rn(tmp10)
    tmp12 = (tmp7 / tmp11)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp6, tmp12, tmp13)
    tmp15 = tmp0 >= tmp5
    tmp16 = tl.full([1], 2, tl.int64)
    tmp17 = tmp0 < tmp16
    tmp18 = tl.load(in_ptr2 + (x4 + 512*x3), tmp15, eviction_policy='evict_last', other=0.0)
    tmp19 = tl.load(in_ptr3 + (x1 + 64*x3), tmp15, eviction_policy='evict_last', other=0.0)
    tmp20 = tl.full([1], 1e-38, tl.float32)
    tmp21 = tl.maximum(tmp19, tmp20, tl.PropagateNan.ALL)
    tmp22 = tl.sqrt_rn(tmp21)
    tmp23 = (tmp18 / tmp22)
    tmp24 = tl.full(tmp23.shape, 0.0, tmp23.dtype)
    tmp25 = tl.where(tmp15, tmp23, tmp24)
    tmp26 = tl.where(tmp6, tmp14, tmp25)
    tl.store(out_ptr0 + (x4 + 1024*x5), tmp26, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/6x/c6xxfyiawpm4pkktqlnyr2ogahksbuvdnrj3fmujxoxqqf4qo3hz.py
# Topologically Sorted Source Nodes: [stack_19, both_5, getitem_84, unbind_28, matmul_52], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_5 => view_182
#   getitem_84 => slice_40
#   matmul_52 => clone_91
#   stack_19 => view_181
#   unbind_28 => unbind_28
# Graph fragment:
#   %cat_23 : Tensor "f32[4, 2, 128, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_23]
#   %view_181 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_23, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_182 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_181, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_40 : Tensor "f32[4, 3, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_182, 1, 0, 3), kwargs = {})
#   %unbind_28 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_40, -3), kwargs = {})
#   %clone_91 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_105,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_91
triton_poi_fused_clone_slice_stack_unbind_view_57 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_57', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_57', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 36864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_57(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 3072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 192)
    x2 = xindex // 768
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (x0 + 8*x1 + 2048*x2), xmask)
    tl.store(out_ptr0 + (x3), tmp0, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/i6/ci6wl3vunpci4e6ah4sflhxvelcaujgqoiqk43q2tjj3kgzmoods.py
# Topologically Sorted Source Nodes: [stack_19, both_5, getitem_84, unbind_28, matmul_53], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
# Source node to ATen node mapping:
#   both_5 => view_182
#   getitem_84 => slice_40
#   matmul_53 => clone_93
#   stack_19 => view_181
#   unbind_28 => unbind_28
# Graph fragment:
#   %cat_23 : Tensor "f32[4, 2, 128, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_23]
#   %view_181 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_23, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_182 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_181, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %slice_40 : Tensor "f32[4, 3, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_182, 1, 0, 3), kwargs = {})
#   %unbind_28 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_40, -3), kwargs = {})
#   %clone_93 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clone.default](args = (%expand_107,), kwargs = {memory_format: torch.contiguous_format})
#   return %clone_93
triton_poi_fused_clone_slice_stack_unbind_view_58 = async_compile.triton('triton_poi_fused_clone_slice_stack_unbind_view_58', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clone_slice_stack_unbind_view_58', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 36864}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clone_slice_stack_unbind_view_58(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 3072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 4)
    x1 = ((xindex // 4) % 192)
    x2 = xindex // 768
    x3 = xindex
    tmp0 = tl.load(in_ptr0 + (4 + x0 + 8*x1 + 2048*x2), xmask)
    tl.store(out_ptr0 + (x3), tmp0, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/iu/ciuazw6vzpavvutw6i6soq5hxexxmegudzlxjkxxyz5b2e5goqwb.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, stack_20, clamp_min_6, sqrt_6, e_6, narrow_12, evens_6, stack_21], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   both_3 => view_113
#   both_5 => view_182
#   clamp_min => clamp_min
#   clamp_min_6 => clamp_min_6
#   e_6 => div_6
#   ends => div
#   evens_6 => cat_25
#   getitem_52 => select_2
#   narrow_12 => slice_41
#   sqrt => sqrt
#   sqrt_6 => sqrt_6
#   stack_12 => view_112
#   stack_19 => view_181
#   stack_20 => view_195
#   stack_21 => cat_26
# Graph fragment:
#   %cat_23 : Tensor "f32[4, 2, 128, 2, 2, 2][2048, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_23]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %view_181 : Tensor "f32[4, 2, 2, 64, 2, 2, 2][2048, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_23, [4, 2, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_182 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_181, [4, 4, 64, 2, 2, 2]), kwargs = {})
#   %view_195 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_24, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_7, 1e-38), kwargs = {})
#   %sqrt_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_6,), kwargs = {})
#   %div_6 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_195, %sqrt_6), kwargs = {})
#   %slice_41 : Tensor "f32[4, 1, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div, 1, 0, 1), kwargs = {})
#   %cat_25 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_41, %div_6], 1), kwargs = {})
#   %cat_26 : Tensor "f32[4, 4, 128, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%cat_25, %view_182], 2), kwargs = {})
#   return %buf143
triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_59 = async_compile.triton('triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_59', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_59', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 1, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 98304}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_59(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = xindex
    x0 = (xindex % 512)
    x1 = xindex // 512
    tmp0 = tl.load(in_ptr0 + (x2), None)
    tl.store(out_ptr0 + (x0 + 1024*x1), tmp0, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/5e/c5e4jg7n5fvzst4cj7ghg564s44dzguhcmhuimfpo2ch7pew24es.py
# Topologically Sorted Source Nodes: [matmul_52, matmul_53, sub_16, matmul_54, matmul_55, add_15, stack_20, square_6, sum_7], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
# Source node to ATen node mapping:
#   add_15 => add_15
#   matmul_52 => view_185
#   matmul_53 => view_188
#   matmul_54 => view_191
#   matmul_55 => view_194
#   square_6 => pow_7
#   stack_20 => cat_24, view_195
#   sub_16 => sub_16
#   sum_7 => sum_7
# Graph fragment:
#   %bmm_52 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_52]
#   %bmm_53 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_53]
#   %bmm_54 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_54]
#   %bmm_55 : Tensor "f32[768, 2, 2][4, 2, 1]cuda:0" = PlaceHolder[target=bmm_55]
#   %cat_24 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_24]
#   %view_185 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_52, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_188 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_53, [4, 3, 64, 2, 2]), kwargs = {})
#   %sub_16 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%view_185, %view_188), kwargs = {})
#   %view_191 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_54, [4, 3, 64, 2, 2]), kwargs = {})
#   %view_194 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%bmm_55, [4, 3, 64, 2, 2]), kwargs = {})
#   %add_15 : Tensor "f32[4, 3, 64, 2, 2][768, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%view_191, %view_194), kwargs = {})
#   %cat_24 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.cat.default](args = ([%sub_16, %add_15], 3), kwargs = {})
#   %view_195 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_24, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %pow_7 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%view_195, 2), kwargs = {})
#   %sum_7 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_7, [-3, -2, -1], True), kwargs = {})
#   return %cat_24,%sum_7
triton_per_fused_add_pow_stack_sub_sum_view_60 = async_compile.triton('triton_per_fused_add_pow_stack_sub_sum_view_60', '''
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
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'out_ptr1': '*fp32', 'xnumel': 'i32', 'r0_numel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]], (6,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_per_fused_add_pow_stack_sub_sum_view_60', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': None, 'atomic_add_found': False, 'num_load': 4, 'num_store': 2, 'num_reduction': 1, 'autotune_hints': (), 'tiling_scores': {'x': 6144, 'r0_': 122880}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False}
)
@triton.jit
def triton_per_fused_add_pow_stack_sub_sum_view_60(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, out_ptr1, xnumel, r0_numel, XBLOCK : tl.constexpr):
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
    r0_2 = r0_index // 2
    r0_1 = (r0_index % 2)
    x0 = xindex
    r0_3 = r0_index
    tmp0 = (r0_2).to(tl.int32)
    tmp1 = tl.full([1, 1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (r0_2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1, 1], 2, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp8 = tl.load(in_ptr1 + (r0_1 + 2*(r0_2) + 4*x0), r0_mask & tmp6 & xmask, eviction_policy='evict_first', other=0.0)
    tmp9 = tmp7 - tmp8
    tmp10 = tl.full(tmp9.shape, 0.0, tmp9.dtype)
    tmp11 = tl.where(tmp6, tmp9, tmp10)
    tmp12 = tmp0 >= tmp5
    tmp13 = tl.full([1, 1], 4, tl.int64)
    tmp14 = tmp0 < tmp13
    tmp15 = tl.load(in_ptr2 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp16 = tl.load(in_ptr3 + (r0_1 + 2*((-2) + r0_2) + 4*x0), r0_mask & tmp12 & xmask, eviction_policy='evict_first', other=0.0)
    tmp17 = tmp15 + tmp16
    tmp18 = tl.full(tmp17.shape, 0.0, tmp17.dtype)
    tmp19 = tl.where(tmp12, tmp17, tmp18)
    tmp20 = tl.where(tmp6, tmp11, tmp19)
    tmp21 = tmp20 * tmp20
    tmp22 = tl.broadcast_to(tmp21, [XBLOCK, R0_BLOCK])
    tmp24 = tl.where(r0_mask & xmask, tmp22, 0)
    tmp25 = tl.sum(tmp24, 1)[:, None].to(tl.float32)
    tl.store(out_ptr0 + (r0_3 + 8*x0), tmp20, r0_mask & xmask)
    tl.store(out_ptr1 + (x0), tmp25, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/6j/c6jn766naipct64rbxjjxsqdk4zhwv37ibmau2wvxcns7bajik7m.py
# Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_20, clamp_min_6, sqrt_6, e_6, narrow_12, evens_6], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
# Source node to ATen node mapping:
#   both_3 => view_113
#   clamp_min => clamp_min
#   clamp_min_6 => clamp_min_6
#   e_6 => div_6
#   ends => div
#   evens_6 => cat_25
#   getitem_52 => select_2
#   narrow_12 => slice_41
#   sqrt => sqrt
#   sqrt_6 => sqrt_6
#   stack_12 => view_112
#   stack_20 => view_195
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %sum_1 : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_1]
#   %cat_24 : Tensor "f32[4, 3, 64, 4, 2][1536, 512, 8, 2, 1]cuda:0" = PlaceHolder[target=cat_24]
#   %sum_7 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0" = PlaceHolder[target=sum_7]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %select_2 : Tensor "f32[4, 8, 64, 2, 2, 2][65536, 8192, 8, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_113, 2, -1), kwargs = {})
#   %clamp_min : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_1, 1e-38), kwargs = {})
#   %sqrt : Tensor "f32[4, 8, 64, 1, 1, 1][512, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min,), kwargs = {})
#   %div : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=4] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_2, %sqrt), kwargs = {})
#   %view_195 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_24, [4, 3, 64, 2, 2, 2]), kwargs = {})
#   %clamp_min_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_7, 1e-38), kwargs = {})
#   %sqrt_6 : Tensor "f32[4, 3, 64, 1, 1, 1][192, 64, 1, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_6,), kwargs = {})
#   %div_6 : Tensor "f32[4, 3, 64, 2, 2, 2][1536, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%view_195, %sqrt_6), kwargs = {})
#   %slice_41 : Tensor "f32[4, 1, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%div, 1, 0, 1), kwargs = {})
#   %cat_25 : Tensor "f32[4, 4, 64, 2, 2, 2][2048, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%slice_41, %div_6], 1), kwargs = {})
#   return %cat_25
triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_61 = async_compile.triton('triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_61', '''
import triton
import triton.language as tl

from torch._inductor.runtime import triton_helpers, triton_heuristics
from torch._inductor.runtime.triton_helpers import libdevice, math as tl_math
from torch._inductor.runtime.hints import AutotuneHint, ReductionHint, TileHint, DeviceProperties
triton_helpers.set_driver_to_gpu()

@triton_heuristics.pointwise(
    size_hints={'x': 8192}, 
    filename=__file__,
    triton_meta={'signature': {'in_ptr0': '*fp32', 'in_ptr1': '*fp32', 'in_ptr2': '*fp32', 'in_ptr3': '*fp32', 'out_ptr0': '*fp32', 'xnumel': 'i32', 'XBLOCK': 'constexpr'}, 'device': DeviceProperties(type='cuda', index=0, multi_processor_count=48, cc=86, major=8, regs_per_multiprocessor=65536, max_threads_per_multi_processor=1536, max_threads_per_block=1024, warp_size=32), 'constants': {}, 'native_matmul': False, 'enable_fp_fusion': True, 'launch_pdl': False, 'disable_ftz': False, 'configs': [{(0,): [['tt.divisibility', 16]], (1,): [['tt.divisibility', 16]], (2,): [['tt.divisibility', 16]], (3,): [['tt.divisibility', 16]], (4,): [['tt.divisibility', 16]], (5,): [['tt.divisibility', 16]]}]},
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_61', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 4, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 130048}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_61(in_ptr0, in_ptr1, in_ptr2, in_ptr3, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = ((xindex // 512) % 4)
    x3 = xindex // 2048
    x4 = (xindex % 512)
    x1 = ((xindex // 8) % 64)
    x5 = xindex // 512
    tmp0 = (x2).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (7680 + x4 + 8192*(x2) + 65536*x3), tmp6, other=0.0)
    tmp8 = tl.load(in_ptr1 + (x1 + 64*(x2) + 512*x3), tmp6, eviction_policy='evict_last', other=0.0)
    tmp9 = tl.full([1], 1e-38, tl.float32)
    tmp10 = tl.maximum(tmp8, tmp9, tl.PropagateNan.ALL)
    tmp11 = tl.sqrt_rn(tmp10)
    tmp12 = (tmp7 / tmp11)
    tmp13 = tl.full(tmp12.shape, 0.0, tmp12.dtype)
    tmp14 = tl.where(tmp6, tmp12, tmp13)
    tmp15 = tmp0 >= tmp5
    tmp16 = tl.full([1], 4, tl.int64)
    tmp17 = tmp0 < tmp16
    tmp18 = tl.load(in_ptr2 + (x4 + 512*((-1) + x2) + 1536*x3), tmp15, other=0.0)
    tmp19 = tl.load(in_ptr3 + (x1 + 64*((-1) + x2) + 192*x3), tmp15, eviction_policy='evict_last', other=0.0)
    tmp20 = tl.full([1], 1e-38, tl.float32)
    tmp21 = tl.maximum(tmp19, tmp20, tl.PropagateNan.ALL)
    tmp22 = tl.sqrt_rn(tmp21)
    tmp23 = (tmp18 / tmp22)
    tmp24 = tl.full(tmp23.shape, 0.0, tmp23.dtype)
    tmp25 = tl.where(tmp15, tmp23, tmp24)
    tmp26 = tl.where(tmp6, tmp14, tmp25)
    tl.store(out_ptr0 + (x4 + 1024*x5), tmp26, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/j3/cj3w4n5mzrno4oxbxho4h7k3wwren22day2ichl3lwyjzodqif3s.py
# Topologically Sorted Source Nodes: [stack_21, both_6, initial, getitem_89, unbind_29, unbind_30, x_1, y_1, mul_8, mul_9, sub_17, sum_8, mul_10, mul_11, add_16, sum_9, stack_22], Original ATen: [aten.stack, aten.view, aten.unsqueeze, aten.slice, aten.unbind, aten.mul, aten.sub, aten.sum, aten.add]
# Source node to ATen node mapping:
#   add_16 => add_16
#   both_6 => view_197
#   getitem_89 => slice_43
#   initial => unsqueeze_13
#   mul_10 => mul_10
#   mul_11 => mul_11
#   mul_8 => mul_8
#   mul_9 => mul_9
#   stack_21 => view_196
#   stack_22 => cat_27, unsqueeze_16, unsqueeze_17
#   sub_17 => sub_17
#   sum_8 => sum_8
#   sum_9 => sum_9
#   unbind_29 => unbind_29
#   unbind_30 => unbind_30
#   x_1 => unsqueeze_14
#   y_1 => unsqueeze_15
# Graph fragment:
#   %cat_26 : Tensor "f32[4, 4, 128, 2, 2, 2][4096, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_26]
#   %primals_3 : Tensor "f32[4, 64, 2, 2][0, 4, 2, 1]cuda:0" = PlaceHolder[target=primals_3]
#   %view_196 : Tensor "f32[4, 4, 2, 64, 2, 2, 2][4096, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_26, [4, 4, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_197 : Tensor "f32[4, 8, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%view_196, [4, 8, 64, 2, 2, 2]), kwargs = {})
#   %unsqueeze_13 : Tensor "f32[4, 1, 64, 2, 2][0, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%primals_3, 1), kwargs = {})
#   %slice_43 : Tensor "f32[4, 7, 64, 2, 2, 2][4096, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.slice.Tensor](args = (%view_197, 1, 0, -1), kwargs = {})
#   %unbind_29 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%slice_43, -3), kwargs = {})
#   %unbind_30 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%unsqueeze_13, -1), kwargs = {})
#   %unsqueeze_14 : Tensor "f32[4, 1, 64, 1, 2][0, 256, 4, 4, 2]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_60, -2), kwargs = {})
#   %unsqueeze_15 : Tensor "f32[4, 1, 64, 1, 2][0, 256, 4, 4, 2]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_61, -2), kwargs = {})
#   %mul_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_58, %unsqueeze_14), kwargs = {})
#   %mul_9 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_59, %unsqueeze_15), kwargs = {})
#   %sub_17 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_8, %mul_9), kwargs = {})
#   %sum_8 : Tensor "f32[4, 7, 64, 2][896, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%sub_17, [-1]), kwargs = {})
#   %mul_10 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_58, %unsqueeze_15), kwargs = {})
#   %mul_11 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_59, %unsqueeze_14), kwargs = {})
#   %add_16 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_10, %mul_11), kwargs = {})
#   %sum_9 : Tensor "f32[4, 7, 64, 2][896, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%add_16, [-1]), kwargs = {})
#   %unsqueeze_16 : Tensor "f32[4, 7, 64, 2, 1][896, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%sum_8, 4), kwargs = {})
#   %unsqueeze_17 : Tensor "f32[4, 7, 64, 2, 1][896, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%sum_9, 4), kwargs = {})
#   %cat_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_16, %unsqueeze_17], -1), kwargs = {})
#   return %cat_27
triton_poi_fused_add_mul_slice_stack_sub_sum_unbind_unsqueeze_view_62 = async_compile.triton('triton_poi_fused_add_mul_slice_stack_sub_sum_unbind_unsqueeze_view_62', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_mul_slice_stack_sub_sum_unbind_unsqueeze_view_62', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 16, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 57344}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_mul_slice_stack_sub_sum_unbind_unsqueeze_view_62(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 7168
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x4 = xindex // 1792
    x5 = ((xindex // 4) % 448)
    x2 = ((xindex // 4) % 64)
    x8 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (2*x1 + 8*x5 + 4096*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 * tmp8
    tmp10 = tl.load(in_ptr0 + (4 + 2*x1 + 8*x5 + 4096*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.load(in_ptr1 + (1 + 4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp12 = tmp10 * tmp11
    tmp13 = tmp9 - tmp12
    tmp14 = tl.load(in_ptr0 + (1 + 2*x1 + 8*x5 + 4096*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp15 = tl.load(in_ptr1 + (2 + 4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tl.load(in_ptr0 + (5 + 2*x1 + 8*x5 + 4096*x4), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.load(in_ptr1 + (3 + 4*x2), tmp6 & xmask, eviction_policy='evict_last', other=0.0)
    tmp19 = tmp17 * tmp18
    tmp20 = tmp16 - tmp19
    tmp21 = tmp13 + tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp6, tmp21, tmp22)
    tmp24 = tmp0 >= tmp5
    tmp25 = tl.full([1], 2, tl.int64)
    tmp26 = tmp0 < tmp25
    tmp27 = tl.load(in_ptr0 + (2*x1 + 8*x5 + 4096*x4), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp28 = tl.load(in_ptr1 + (1 + 4*x2), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp29 = tmp27 * tmp28
    tmp30 = tl.load(in_ptr0 + (4 + 2*x1 + 8*x5 + 4096*x4), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp31 = tl.load(in_ptr1 + (4*x2), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp32 = tmp30 * tmp31
    tmp33 = tmp29 + tmp32
    tmp34 = tl.load(in_ptr0 + (1 + 2*x1 + 8*x5 + 4096*x4), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp35 = tl.load(in_ptr1 + (3 + 4*x2), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp36 = tmp34 * tmp35
    tmp37 = tl.load(in_ptr0 + (5 + 2*x1 + 8*x5 + 4096*x4), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp38 = tl.load(in_ptr1 + (2 + 4*x2), tmp24 & xmask, eviction_policy='evict_last', other=0.0)
    tmp39 = tmp37 * tmp38
    tmp40 = tmp36 + tmp39
    tmp41 = tmp33 + tmp40
    tmp42 = tl.full(tmp41.shape, 0.0, tmp41.dtype)
    tmp43 = tl.where(tmp24, tmp41, tmp42)
    tmp44 = tl.where(tmp6, tmp23, tmp43)
    tl.store(out_ptr0 + (x8), tmp44, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/x3/cx3dib5cpuyjf7jcm2y2pgj25paov6se6443czb5uyxnmeerznq3.py
# Topologically Sorted Source Nodes: [initial, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, inputs], Original ATen: [aten.unsqueeze, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.cat]
# Source node to ATen node mapping:
#   clamp_min_7 => clamp_min_7
#   initial => unsqueeze_13
#   inputs => cat_28
#   sqrt_7 => sqrt_7
#   square_7 => pow_8
#   sum_10 => sum_10
#   truediv_7 => div_7
# Graph fragment:
#   %primals_3 : Tensor "f32[4, 64, 2, 2][0, 4, 2, 1]cuda:0" = PlaceHolder[target=primals_3]
#   %cat_27 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_27]
#   %unsqueeze_13 : Tensor "f32[4, 1, 64, 2, 2][0, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%primals_3, 1), kwargs = {})
#   %pow_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%cat_27, 2), kwargs = {})
#   %sum_10 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_8, [-2, -1], True), kwargs = {})
#   %clamp_min_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_10, 1e-38), kwargs = {})
#   %sqrt_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_7,), kwargs = {})
#   %div_7 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%cat_27, %sqrt_7), kwargs = {})
#   %cat_28 : Tensor "f32[4, 8, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_13, %div_7], 1), kwargs = {})
#   return %cat_28
triton_poi_fused_cat_clamp_min_div_pow_sqrt_sum_unsqueeze_63 = async_compile.triton('triton_poi_fused_cat_clamp_min_div_pow_sqrt_sum_unsqueeze_63', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_cat_clamp_min_div_pow_sqrt_sum_unsqueeze_63', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 6, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 95232}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_cat_clamp_min_div_pow_sqrt_sum_unsqueeze_63(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 8192
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x2 = ((xindex // 256) % 8)
    x5 = (xindex % 256)
    x3 = xindex // 2048
    x1 = ((xindex // 4) % 64)
    x6 = xindex
    tmp0 = (x2).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x2).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tmp0 >= tmp5
    tmp9 = tl.full([1], 8, tl.int64)
    tmp10 = tmp0 < tmp9
    tmp11 = tl.load(in_ptr1 + (x5 + 256*((-1) + x2) + 1792*x3), tmp8, other=0.0)
    tmp12 = tl.load(in_ptr1 + (4*x1 + 256*((-1) + x2) + 1792*x3), tmp8, eviction_policy='evict_last', other=0.0)
    tmp13 = tmp12 * tmp12
    tmp14 = tl.load(in_ptr1 + (1 + 4*x1 + 256*((-1) + x2) + 1792*x3), tmp8, eviction_policy='evict_last', other=0.0)
    tmp15 = tmp14 * tmp14
    tmp16 = tmp13 + tmp15
    tmp17 = tl.load(in_ptr1 + (2 + 4*x1 + 256*((-1) + x2) + 1792*x3), tmp8, eviction_policy='evict_last', other=0.0)
    tmp18 = tmp17 * tmp17
    tmp19 = tmp16 + tmp18
    tmp20 = tl.load(in_ptr1 + (3 + 4*x1 + 256*((-1) + x2) + 1792*x3), tmp8, eviction_policy='evict_last', other=0.0)
    tmp21 = tmp20 * tmp20
    tmp22 = tmp19 + tmp21
    tmp23 = tl.full([1], 1e-38, tl.float32)
    tmp24 = tl.maximum(tmp22, tmp23, tl.PropagateNan.ALL)
    tmp25 = tl.sqrt_rn(tmp24)
    tmp26 = (tmp11 / tmp25)
    tmp27 = tl.full(tmp26.shape, 0.0, tmp26.dtype)
    tmp28 = tl.where(tmp8, tmp26, tmp27)
    tmp29 = tl.where(tmp6, tmp7, tmp28)
    tl.store(out_ptr0 + (x6), tmp29, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/jz/cjzjr333bmxae25ilblxagcq424ujy34hjg5kfnourhicg5uiykf.py
# Topologically Sorted Source Nodes: [stack_12, both_3, initial, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, inputs, unsqueeze_11, unbind_31, unbind_32, x_3, y_3, mul_12, mul_13, sub_18, sum_11, mul_14, mul_15, add_17, sum_12, stack_23], Original ATen: [aten.stack, aten.view, aten.unsqueeze, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.cat, aten.unbind, aten.mul, aten.sub, aten.add]
# Source node to ATen node mapping:
#   add_17 => add_17
#   both_3 => view_113
#   clamp_min_7 => clamp_min_7
#   initial => unsqueeze_13
#   inputs => cat_28
#   mul_12 => mul_12
#   mul_13 => mul_13
#   mul_14 => mul_14
#   mul_15 => mul_15
#   sqrt_7 => sqrt_7
#   square_7 => pow_8
#   stack_12 => view_112
#   stack_23 => cat_29, unsqueeze_21, unsqueeze_22
#   sub_18 => sub_18
#   sum_10 => sum_10
#   sum_11 => sum_11
#   sum_12 => sum_12
#   truediv_7 => div_7
#   unbind_31 => unbind_31
#   unbind_32 => unbind_32
#   unsqueeze_11 => unsqueeze_18
#   x_3 => unsqueeze_19
#   y_3 => unsqueeze_20
# Graph fragment:
#   %cat_15 : Tensor "f32[4, 8, 8, 128, 2, 2, 2][65536, 8192, 1024, 8, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_15]
#   %cat_28 : Tensor "f32[4, 8, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_28]
#   %view_112 : Tensor "f32[4, 8, 8, 2, 64, 2, 2, 2][65536, 8192, 1024, 512, 8, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_15, [4, 8, 8, 2, 64, 2, 2, 2]), kwargs = {})
#   %view_113 : Tensor "f32[4, 8, 16, 64, 2, 2, 2][65536, 8192, 512, 8, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%view_112, [4, 8, 16, 64, 2, 2, 2]), kwargs = {})
#   %unsqueeze_13 : Tensor "f32[4, 1, 64, 2, 2][0, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%primals_3, 1), kwargs = {})
#   %pow_8 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%cat_27, 2), kwargs = {})
#   %sum_10 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_8, [-2, -1], True), kwargs = {})
#   %clamp_min_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_10, 1e-38), kwargs = {})
#   %sqrt_7 : Tensor "f32[4, 7, 64, 1, 1][448, 64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_7,), kwargs = {})
#   %div_7 : Tensor "f32[4, 7, 64, 2, 2][1792, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%cat_27, %sqrt_7), kwargs = {})
#   %cat_28 : Tensor "f32[4, 8, 64, 2, 2][2048, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_13, %div_7], 1), kwargs = {})
#   %unsqueeze_18 : Tensor "f32[4, 8, 1, 64, 2, 2][2048, 256, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%cat_28, 2), kwargs = {})
#   %unbind_31 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%view_113, -3), kwargs = {})
#   %unbind_32 : [num_users=2] = call_function[target=torch.ops.aten.unbind.int](args = (%unsqueeze_18, -1), kwargs = {})
#   %unsqueeze_19 : Tensor "f32[4, 8, 1, 64, 1, 2][2048, 256, 256, 4, 4, 2]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_64, -2), kwargs = {})
#   %unsqueeze_20 : Tensor "f32[4, 8, 1, 64, 1, 2][2048, 256, 256, 4, 4, 2]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%getitem_65, -2), kwargs = {})
#   %mul_12 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_62, %unsqueeze_19), kwargs = {})
#   %mul_13 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_63, %unsqueeze_20), kwargs = {})
#   %sub_18 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_12, %mul_13), kwargs = {})
#   %sum_11 : Tensor "f32[4, 8, 16, 64, 2][16384, 2048, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%sub_18, [-1]), kwargs = {})
#   %mul_14 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_62, %unsqueeze_20), kwargs = {})
#   %mul_15 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_63, %unsqueeze_19), kwargs = {})
#   %add_17 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_14, %mul_15), kwargs = {})
#   %sum_12 : Tensor "f32[4, 8, 16, 64, 2][16384, 2048, 128, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%add_17, [-1]), kwargs = {})
#   %unsqueeze_21 : Tensor "f32[4, 8, 16, 64, 2, 1][16384, 2048, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%sum_11, 5), kwargs = {})
#   %unsqueeze_22 : Tensor "f32[4, 8, 16, 64, 2, 1][16384, 2048, 128, 2, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%sum_12, 5), kwargs = {})
#   %cat_29 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_21, %unsqueeze_22], -1), kwargs = {})
#   return %cat_29
triton_poi_fused_add_cat_clamp_min_div_mul_pow_sqrt_stack_sub_sum_unbind_unsqueeze_view_64 = async_compile.triton('triton_poi_fused_add_cat_clamp_min_div_mul_pow_sqrt_stack_sub_sum_unbind_unsqueeze_view_64', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_add_cat_clamp_min_div_mul_pow_sqrt_stack_sub_sum_unbind_unsqueeze_view_64', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 16, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 1048576}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_add_cat_clamp_min_div_mul_pow_sqrt_stack_sub_sum_unbind_unsqueeze_view_64(in_ptr0, in_ptr1, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 131072
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = tl.full([XBLOCK], True, tl.int1)[:]
    x0 = (xindex % 2)
    x1 = ((xindex // 2) % 2)
    x5 = xindex // 4
    x2 = ((xindex // 4) % 64)
    x4 = xindex // 4096
    x7 = xindex
    tmp0 = (x0).to(tl.int32)
    tmp1 = tl.full([1], 0, tl.int64)
    tmp2 = tmp0 >= tmp1
    tmp3 = (x0).to(tl.int64)
    tmp4 = (tmp3).to(tl.int64)
    tmp5 = tl.full([1], 1, tl.int64)
    tmp6 = tmp4 < tmp5
    tmp7 = tl.load(in_ptr0 + (2*x1 + 8*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp8 = tl.load(in_ptr1 + (4*x2 + 256*x4), tmp6, eviction_policy='evict_last', other=0.0)
    tmp9 = tmp7 * tmp8
    tmp10 = tl.load(in_ptr0 + (4 + 2*x1 + 8*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp11 = tl.load(in_ptr1 + (1 + 4*x2 + 256*x4), tmp6, eviction_policy='evict_last', other=0.0)
    tmp12 = tmp10 * tmp11
    tmp13 = tmp9 - tmp12
    tmp14 = tl.load(in_ptr0 + (1 + 2*x1 + 8*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp15 = tl.load(in_ptr1 + (2 + 4*x2 + 256*x4), tmp6, eviction_policy='evict_last', other=0.0)
    tmp16 = tmp14 * tmp15
    tmp17 = tl.load(in_ptr0 + (5 + 2*x1 + 8*x5), tmp6, eviction_policy='evict_last', other=0.0)
    tmp18 = tl.load(in_ptr1 + (3 + 4*x2 + 256*x4), tmp6, eviction_policy='evict_last', other=0.0)
    tmp19 = tmp17 * tmp18
    tmp20 = tmp16 - tmp19
    tmp21 = tmp13 + tmp20
    tmp22 = tl.full(tmp21.shape, 0.0, tmp21.dtype)
    tmp23 = tl.where(tmp6, tmp21, tmp22)
    tmp24 = tmp0 >= tmp5
    tmp25 = tl.full([1], 2, tl.int64)
    tmp26 = tmp0 < tmp25
    tmp27 = tl.load(in_ptr0 + (2*x1 + 8*x5), tmp24, eviction_policy='evict_last', other=0.0)
    tmp28 = tl.load(in_ptr1 + (1 + 4*x2 + 256*x4), tmp24, eviction_policy='evict_last', other=0.0)
    tmp29 = tmp27 * tmp28
    tmp30 = tl.load(in_ptr0 + (4 + 2*x1 + 8*x5), tmp24, eviction_policy='evict_last', other=0.0)
    tmp31 = tl.load(in_ptr1 + (4*x2 + 256*x4), tmp24, eviction_policy='evict_last', other=0.0)
    tmp32 = tmp30 * tmp31
    tmp33 = tmp29 + tmp32
    tmp34 = tl.load(in_ptr0 + (1 + 2*x1 + 8*x5), tmp24, eviction_policy='evict_last', other=0.0)
    tmp35 = tl.load(in_ptr1 + (3 + 4*x2 + 256*x4), tmp24, eviction_policy='evict_last', other=0.0)
    tmp36 = tmp34 * tmp35
    tmp37 = tl.load(in_ptr0 + (5 + 2*x1 + 8*x5), tmp24, eviction_policy='evict_last', other=0.0)
    tmp38 = tl.load(in_ptr1 + (2 + 4*x2 + 256*x4), tmp24, eviction_policy='evict_last', other=0.0)
    tmp39 = tmp37 * tmp38
    tmp40 = tmp36 + tmp39
    tmp41 = tmp33 + tmp40
    tmp42 = tl.full(tmp41.shape, 0.0, tmp41.dtype)
    tmp43 = tl.where(tmp24, tmp41, tmp42)
    tmp44 = tl.where(tmp6, tmp23, tmp43)
    tl.store(out_ptr0 + (x7), tmp44, None)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/n4/cn4i6nynnozr4kiftueovioutzo4en3jd4crr75zbtu5hhnlpzti.py
# Topologically Sorted Source Nodes: [flatten_7, getitem_103, square_12, sum_13, clamp_min_8, sqrt_8, truediv_11], Original ATen: [aten.view, aten.select, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div]
# Source node to ATen node mapping:
#   clamp_min_8 => clamp_min_8
#   flatten_7 => view_198
#   getitem_103 => select_3
#   sqrt_8 => sqrt_8
#   square_12 => pow_13
#   sum_13 => sum_13
#   truediv_11 => div_11
# Graph fragment:
#   %cat_29 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_29]
#   %view_198 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_29, [4, 128, 64, 2, 2]), kwargs = {})
#   %select_3 : Tensor "f32[4, 64, 2, 2][32768, 4, 2, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.select.int](args = (%view_198, 1, -1), kwargs = {})
#   %pow_13 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%select_3, 2), kwargs = {})
#   %sum_13 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sum.dim_IntList](args = (%pow_13, [-2, -1], True), kwargs = {})
#   %clamp_min_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.clamp_min.default](args = (%sum_13, 1e-38), kwargs = {})
#   %sqrt_8 : Tensor "f32[4, 64, 1, 1][64, 1, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sqrt.default](args = (%clamp_min_8,), kwargs = {})
#   %div_11 : Tensor "f32[4, 64, 2, 2][256, 4, 2, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%select_3, %sqrt_8), kwargs = {})
#   return %div_11
triton_poi_fused_clamp_min_div_pow_select_sqrt_sum_view_65 = async_compile.triton('triton_poi_fused_clamp_min_div_pow_select_sqrt_sum_view_65', '''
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
    inductor_meta={'grid_type': 'Grid1D', 'kernel_name': 'triton_poi_fused_clamp_min_div_pow_select_sqrt_sum_view_65', 'mutated_arg_names': [], 'optimize_mem': False, 'no_x_dim': False, 'atomic_add_found': False, 'num_load': 5, 'num_store': 1, 'num_reduction': 0, 'autotune_hints': (), 'tiling_scores': {'x': 12288}, 'backend_hash': 'DA8100DE22E305C74404C871C8CA8ECFA5E89406DDB4A82DCED06828669CEE59', 'assert_indirect_indexing': True, 'autotune_local_cache': True, 'autotune_pointwise': True, 'autotune_remote_cache': None, 'force_disable_caches': False, 'dynamic_scale_rblock': True, 'incremental_autotune': False, 'max_autotune': False, 'max_autotune_pointwise': False, 'min_split_scan_rblock': 256, 'spill_threshold': 16, 'store_cubin': False, 'deterministic': False, 'batch_invariant': False, 'force_filter_reduction_configs': False, 'mix_order_reduction_allow_multi_stages': True, 'dynamic_disable_pipelining': True, 'are_deterministic_algorithms_enabled': False},
    min_elem_per_thread=0
)
@triton.jit
def triton_poi_fused_clamp_min_div_pow_select_sqrt_sum_view_65(in_ptr0, out_ptr0, xnumel, XBLOCK : tl.constexpr):
    xnumel = 1024
    xoffset = tl.program_id(0) * XBLOCK
    xindex = xoffset + tl.arange(0, XBLOCK)[:]
    xmask = xindex < xnumel
    x2 = xindex // 256
    x3 = (xindex % 256)
    x1 = ((xindex // 4) % 64)
    x4 = xindex
    tmp0 = tl.load(in_ptr0 + (32512 + x3 + 32768*x2), xmask)
    tmp1 = tl.load(in_ptr0 + (32512 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp3 = tl.load(in_ptr0 + (32513 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp6 = tl.load(in_ptr0 + (32514 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
    tmp9 = tl.load(in_ptr0 + (32515 + 4*x1 + 32768*x2), xmask, eviction_policy='evict_last')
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
    tl.store(out_ptr0 + (x4), tmp15, xmask)
''', device_str='cuda')


# kernel path: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/.stage1b-build-87jiywq4/inductor/sc/cscgrzlrzjcv4dxlhzgd2kdjfxxvtuddx3crj4h4rrwcl7qnpa67.py
# Topologically Sorted Source Nodes: [flatten_7, flatten_8, unbind_33, square_8, square_9, upper, square_10, square_11, lower, norm, good, denom, mul_16, mul_17, add_21, mul_18, truediv_8, mul_19, mul_20, sub_19, mul_21, truediv_9, sub_20, truediv_10, where_1, stack_24], Original ATen: [aten.view, aten.unbind, aten.pow, aten.add, aten.gt, aten.scalar_tensor, aten.where, aten.mul, aten.div, aten.sub, aten.stack]
# Source node to ATen node mapping:
#   add_21 => add_21
#   denom => full_default, where
#   flatten_7 => view_198
#   flatten_8 => view_199
#   good => gt
#   lower => add_19
#   mul_16 => mul_16
#   mul_17 => mul_17
#   mul_18 => mul_18
#   mul_19 => mul_19
#   mul_20 => mul_20
#   mul_21 => mul_21
#   norm => add_20
#   square_10 => pow_11
#   square_11 => pow_12
#   square_8 => pow_9
#   square_9 => pow_10
#   stack_24 => cat_30, unsqueeze_23, unsqueeze_24, unsqueeze_25
#   sub_19 => sub_19
#   sub_20 => sub_20
#   truediv_10 => div_10
#   truediv_8 => div_8
#   truediv_9 => div_9
#   unbind_33 => unbind_33
#   upper => add_18
#   where_1 => full_default_1, where_1
# Graph fragment:
#   %cat_29 : Tensor "f32[4, 8, 16, 64, 2, 2][32768, 4096, 256, 4, 2, 1]cuda:0" = PlaceHolder[target=cat_29]
#   %view_198 : Tensor "f32[4, 128, 64, 2, 2][32768, 256, 4, 2, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.reshape.default](args = (%cat_29, [4, 128, 64, 2, 2]), kwargs = {})
#   %view_199 : Tensor "f32[4, 128, 64, 4][32768, 256, 4, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.reshape.default](args = (%view_198, [4, 128, 64, 4]), kwargs = {})
#   %unbind_33 : [num_users=4] = call_function[target=torch.ops.aten.unbind.int](args = (%view_199, -1), kwargs = {})
#   %pow_9 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_66, 2), kwargs = {})
#   %pow_10 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_67, 2), kwargs = {})
#   %add_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%pow_9, %pow_10), kwargs = {})
#   %pow_11 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_68, 2), kwargs = {})
#   %pow_12 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.pow.Tensor_Scalar](args = (%getitem_69, 2), kwargs = {})
#   %add_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%pow_11, %pow_12), kwargs = {})
#   %add_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.add.Tensor](args = (%add_18, %add_19), kwargs = {})
#   %gt : Tensor "b8[4, 128, 64][8192, 64, 1]cuda:0"[num_users=2] = call_function[target=torch.ops.aten.gt.Scalar](args = (%add_20, 1e-30), kwargs = {})
#   %full_default : Tensor "f32[][]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.full.default](args = ([], 1.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %where : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=3] = call_function[target=torch.ops.aten.where.self](args = (%gt, %add_20, %full_default), kwargs = {})
#   %mul_16 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_66, %getitem_68), kwargs = {})
#   %mul_17 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_67, %getitem_69), kwargs = {})
#   %add_21 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.add.Tensor](args = (%mul_16, %mul_17), kwargs = {})
#   %mul_18 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%add_21, 2), kwargs = {})
#   %div_8 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%mul_18, %where), kwargs = {})
#   %mul_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_66, %getitem_69), kwargs = {})
#   %mul_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%getitem_67, %getitem_68), kwargs = {})
#   %sub_19 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%mul_19, %mul_20), kwargs = {})
#   %mul_21 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.mul.Tensor](args = (%sub_19, 2), kwargs = {})
#   %div_9 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%mul_21, %where), kwargs = {})
#   %sub_20 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.sub.Tensor](args = (%add_18, %add_19), kwargs = {})
#   %div_10 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.div.Tensor](args = (%sub_20, %where), kwargs = {})
#   %full_default_1 : Tensor "f32[][]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.full.default](args = ([], 1.0), kwargs = {dtype: torch.float32, layout: torch.strided, device: cuda:0, pin_memory: False})
#   %where_1 : Tensor "f32[4, 128, 64][8192, 64, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.where.self](args = (%gt, %div_10, %full_default_1), kwargs = {})
#   %unsqueeze_23 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%div_8, 3), kwargs = {})
#   %unsqueeze_24 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%div_9, 3), kwargs = {})
#   %unsqueeze_25 : Tensor "f32[4, 128, 64, 1][8192, 64, 1, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.unsqueeze.default](args = (%where_1, 3), kwargs = {})
#   %cat_30 : Tensor "f32[4, 128, 64, 3][24576, 192, 3, 1]cuda:0"[num_users=1] = call_function[target=torch.ops.aten.cat.default](args = ([%unsqueeze_23, %unsqueeze_24, %unsqueeze_25], -1), kwargs = {})
#   return %cat_30
triton_poi_fused_add_div_gt_mul_pow_scalar_tensor_stack_sub_unbind_view_where_66 = async_compile.triton('triton_poi_fused_add_div_gt_mul_pow_scalar_tensor_stack_sub_unbind_view_where_66', '''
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
        primals_1, primals_2, primals_3 = args
        args.clear()
        with torch.cuda._DeviceGuard(0):
            torch.cuda.set_device(0)
            buf115 = empty_strided_cuda((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), torch.float32)
            buf150 = empty_strided_cuda((4, 0, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), torch.float32)
            buf151 = empty_strided_cuda((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), torch.float32)
            buf152 = empty_strided_cuda((4, 0, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), torch.bool)
            buf153 = empty_strided_cuda((4, 0, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), torch.float32)
            assert_size_stride_grouped((primals_2, primals_1), ((4, 128, 64, 2), (4, 128, 64, 2, 2)), ((16384, 128, 2, 1), (32768, 256, 4, 2, 1)), 'input')
            primals_2 = copy_if_misaligned(primals_2)
            primals_1 = copy_if_misaligned(primals_1)
            buf0 = empty_strided_cuda((4, 128, 64, 4, 2), (65536, 512, 8, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [unbind, unsqueeze, unsqueeze_1, mul, unsqueeze_2, unsqueeze_3, mul_1, outer, unsqueeze_5, mul_2, unsqueeze_7, mul_3, cross, r, i, eye, mul_4, mul_5, sub_1, sub_2, mul_6, mul_7, add_1, neg, matrices], Original ATen: [aten.unbind, aten.unsqueeze, aten.mul, aten.add, aten.sub, aten.select, aten.eye, aten.neg, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_eye_mul_neg_select_stack_sub_unbind_unsqueeze_0.run(primals_2, primals_1, buf0, 262144, stream=raw_stream0)
            buf58 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_46, unbind_15, matmul_28], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_1.run(buf0, buf58, 57344, stream=raw_stream0)
            buf61 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_46, unbind_15, matmul_29], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_2.run(buf0, buf61, 57344, stream=raw_stream0)
            buf1 = empty_strided_cuda((4, 8, 8, 64, 2, 2), (16384, 2048, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, unbind_1, matmul], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_3.run(buf0, buf1, 65536, stream=raw_stream0)
            buf2 = empty_strided_cuda((4, 8, 8, 64, 2, 2), (16384, 2048, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_5, unbind_2, matmul], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_4.run(buf0, buf2, 65536, stream=raw_stream0)
            buf3 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, getitem_5, unbind_1, unbind_2, matmul], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf1, (16384, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf2, (16384, 2, 2), (4, 2, 1), 0), out=buf3)
            buf4 = empty_strided_cuda((4, 8, 8, 64, 2, 2), (16384, 2048, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, unbind_1, matmul_1], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_5.run(buf0, buf4, 65536, stream=raw_stream0)
            buf5 = empty_strided_cuda((4, 8, 8, 64, 2, 2), (16384, 2048, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_5, unbind_2, matmul_1], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_6.run(buf0, buf5, 65536, stream=raw_stream0)
            buf6 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, getitem_5, unbind_1, unbind_2, matmul_1], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf4, (16384, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf5, (16384, 2, 2), (4, 2, 1), 0), out=buf6)
            buf7 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, getitem_5, unbind_1, unbind_2, matmul, matmul_1, matmul_2], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf1, (16384, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf5, (16384, 2, 2), (4, 2, 1), 0), out=buf7)
            buf8 = empty_strided_cuda((16384, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, getitem_4, getitem_5, unbind_1, unbind_2, matmul, matmul_1, matmul_3], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf4, (16384, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf2, (16384, 2, 2), (4, 2, 1), 0), out=buf8)
            buf47 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_40, unbind_13, matmul_24], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_7.run(buf3, buf6, buf7, buf8, buf47, 24576, stream=raw_stream0)
            buf50 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_40, unbind_13, matmul_25], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_8.run(buf3, buf6, buf7, buf8, buf50, 24576, stream=raw_stream0)
            buf9 = empty_strided_cuda((4, 8, 4, 64, 2, 2), (8192, 1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, unbind_3, matmul_4], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_9.run(buf3, buf6, buf7, buf8, buf9, 32768, stream=raw_stream0)
            buf10 = empty_strided_cuda((4, 8, 4, 64, 2, 2), (8192, 1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_11, unbind_4, matmul_4], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_10.run(buf3, buf6, buf7, buf8, buf10, 32768, stream=raw_stream0)
            buf11 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, getitem_11, unbind_3, unbind_4, matmul_4], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf9, (8192, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf10, (8192, 2, 2), (4, 2, 1), 0), out=buf11)
            buf12 = empty_strided_cuda((4, 8, 4, 64, 2, 2), (8192, 1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, unbind_3, matmul_5], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_11.run(buf3, buf6, buf7, buf8, buf12, 32768, stream=raw_stream0)
            buf13 = empty_strided_cuda((4, 8, 4, 64, 2, 2), (8192, 1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_11, unbind_4, matmul_5], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_12.run(buf3, buf6, buf7, buf8, buf13, 32768, stream=raw_stream0)
            buf14 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, getitem_11, unbind_3, unbind_4, matmul_5], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf12, (8192, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf13, (8192, 2, 2), (4, 2, 1), 0), out=buf14)
            buf15 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, getitem_11, unbind_3, unbind_4, matmul_4, matmul_5, matmul_6], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf9, (8192, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf13, (8192, 2, 2), (4, 2, 1), 0), out=buf15)
            buf16 = empty_strided_cuda((8192, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, getitem_10, getitem_11, unbind_3, unbind_4, matmul_4, matmul_5, matmul_7], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf12, (8192, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf10, (8192, 2, 2), (4, 2, 1), 0), out=buf16)
            buf36 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_34, unbind_11, matmul_20], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_13.run(buf11, buf14, buf15, buf16, buf36, 8192, stream=raw_stream0)
            buf39 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_34, unbind_11, matmul_21], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_14.run(buf11, buf14, buf15, buf16, buf39, 8192, stream=raw_stream0)
            buf17 = empty_strided_cuda((4, 8, 2, 64, 2, 2), (4096, 512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, unbind_5, matmul_8], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_15.run(buf11, buf14, buf15, buf16, buf17, 16384, stream=raw_stream0)
            buf18 = empty_strided_cuda((4, 8, 2, 64, 2, 2), (4096, 512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_17, unbind_6, matmul_8], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_16.run(buf11, buf14, buf15, buf16, buf18, 16384, stream=raw_stream0)
            buf19 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, getitem_17, unbind_5, unbind_6, matmul_8], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf17, (4096, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf18, (4096, 2, 2), (4, 2, 1), 0), out=buf19)
            buf20 = empty_strided_cuda((4, 8, 2, 64, 2, 2), (4096, 512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, unbind_5, matmul_9], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_17.run(buf11, buf14, buf15, buf16, buf20, 16384, stream=raw_stream0)
            buf21 = empty_strided_cuda((4, 8, 2, 64, 2, 2), (4096, 512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_17, unbind_6, matmul_9], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_18.run(buf11, buf14, buf15, buf16, buf21, 16384, stream=raw_stream0)
            buf22 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, getitem_17, unbind_5, unbind_6, matmul_9], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf20, (4096, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf21, (4096, 2, 2), (4, 2, 1), 0), out=buf22)
            buf23 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, getitem_17, unbind_5, unbind_6, matmul_8, matmul_9, matmul_10], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf17, (4096, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf21, (4096, 2, 2), (4, 2, 1), 0), out=buf23)
            buf24 = empty_strided_cuda((4096, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, getitem_16, getitem_17, unbind_5, unbind_6, matmul_8, matmul_9, matmul_11], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf20, (4096, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf18, (4096, 2, 2), (4, 2, 1), 0), out=buf24)
            buf25 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, unbind_7, matmul_12], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_19.run(buf19, buf22, buf23, buf24, buf25, 8192, stream=raw_stream0)
            buf26 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_23, unbind_8, matmul_12], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_20.run(buf19, buf22, buf23, buf24, buf26, 8192, stream=raw_stream0)
            buf27 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, getitem_23, unbind_7, unbind_8, matmul_12], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf25, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf26, (2048, 2, 2), (4, 2, 1), 0), out=buf27)
            buf28 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, unbind_7, matmul_13], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_21.run(buf19, buf22, buf23, buf24, buf28, 8192, stream=raw_stream0)
            buf29 = empty_strided_cuda((4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_23, unbind_8, matmul_13], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_clone_slice_stack_sub_unbind_view_22.run(buf19, buf22, buf23, buf24, buf29, 8192, stream=raw_stream0)
            buf30 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, getitem_23, unbind_7, unbind_8, matmul_13], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf28, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf29, (2048, 2, 2), (4, 2, 1), 0), out=buf30)
            buf31 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, getitem_23, unbind_7, unbind_8, matmul_12, matmul_13, matmul_14], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf25, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf29, (2048, 2, 2), (4, 2, 1), 0), out=buf31)
            buf32 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, getitem_22, getitem_23, unbind_7, unbind_8, matmul_12, matmul_13, matmul_15], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf28, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf26, (2048, 2, 2), (4, 2, 1), 0), out=buf32)
            buf35 = empty_strided_cuda((4, 8, 1, 128, 2, 2, 2), (8192, 1024, 1024, 8, 4, 2, 1), torch.float32)
            buf33 = reinterpret_tensor(buf35, (4, 8, 1, 64, 2, 2, 2), (8192, 1024, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, narrow, evens], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_23.run(buf19, buf22, buf23, buf24, buf33, 16384, stream=raw_stream0)
            buf156 = empty_strided_cuda((4, 8, 2, 64, 4, 2), (8192, 1024, 512, 8, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_stack_sub_view_24.run(buf19, buf22, buf23, buf24, buf156, 32768, stream=raw_stream0)
            del buf19
            del buf22
            del buf23
            buf34 = reinterpret_tensor(buf35, (4, 8, 1, 64, 2, 2, 2), (8192, 1024, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [matmul_8, matmul_9, sub_5, matmul_10, matmul_11, add_4, item_2, matmul_12, matmul_13, sub_6, matmul_14, matmul_15, add_5, item_3, narrow, evens, stack_6], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_25.run(buf27, buf30, buf31, buf32, buf34, 16384, stream=raw_stream0)
            buf157 = reinterpret_tensor(buf24, (4, 8, 1, 64, 4, 2), (4096, 512, 512, 8, 2, 1), 0); del buf24  # reuse
            # Topologically Sorted Source Nodes: [matmul_12, matmul_13, sub_6, matmul_14, matmul_15, add_5, item_3], Original ATen: [aten.view, aten.sub, aten.add, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_stack_sub_view_26.run(buf27, buf30, buf31, buf32, buf157, 16384, stream=raw_stream0)
            buf37 = reinterpret_tensor(buf32, (4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), 0); del buf32  # reuse
            # Topologically Sorted Source Nodes: [stack_6, both, getitem_35, unbind_12, matmul_20], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_27.run(buf35, buf37, 8192, stream=raw_stream0)
            del buf33
            del buf34
            buf38 = buf31; del buf31  # reuse
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, stack_6, both, getitem_34, getitem_35, unbind_11, unbind_12, matmul_20], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf36, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf37, (2048, 2, 2), (4, 2, 1), 0), out=buf38)
            buf40 = reinterpret_tensor(buf30, (4, 8, 1, 64, 2, 2), (2048, 256, 256, 4, 2, 1), 0); del buf30  # reuse
            # Topologically Sorted Source Nodes: [stack_6, both, getitem_35, unbind_12, matmul_21], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_28.run(buf35, buf40, 8192, stream=raw_stream0)
            buf46 = empty_strided_cuda((4, 8, 2, 128, 2, 2, 2), (16384, 2048, 1024, 8, 4, 2, 1), torch.float32)
            buf45 = reinterpret_tensor(buf46, (4, 8, 2, 64, 2, 2, 2), (16384, 2048, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [stack_6, both, stack_8], Original ATen: [aten.stack, aten.view]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_stack_view_29.run(buf35, buf45, 32768, stream=raw_stream0)
            del buf35
            buf41 = buf27; del buf27  # reuse
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, stack_6, both, getitem_34, getitem_35, unbind_11, unbind_12, matmul_21], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf39, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf40, (2048, 2, 2), (4, 2, 1), 0), out=buf41)
            buf42 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, stack_6, both, getitem_34, getitem_35, unbind_11, unbind_12, matmul_20, matmul_21, matmul_22], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf36, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf40, (2048, 2, 2), (4, 2, 1), 0), out=buf42)
            buf43 = empty_strided_cuda((2048, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, stack_6, both, getitem_34, getitem_35, unbind_11, unbind_12, matmul_20, matmul_21, matmul_23], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf39, (2048, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf37, (2048, 2, 2), (4, 2, 1), 0), out=buf43)
            buf44 = reinterpret_tensor(buf46, (4, 8, 2, 64, 2, 2, 2), (16384, 2048, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [matmul_4, matmul_5, sub_4, matmul_6, matmul_7, add_3, item_1, matmul_20, matmul_21, sub_8, matmul_22, matmul_23, add_7, e_1, narrow_2, evens_1], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_30.run(buf11, buf14, buf15, buf16, buf38, buf41, buf42, buf43, buf44, 32768, stream=raw_stream0)
            del buf11
            del buf14
            del buf15
            del buf16
            del buf38
            del buf41
            del buf42
            del buf43
            buf48 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_8, both_1, getitem_41, unbind_14, matmul_24], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_31.run(buf46, buf48, 24576, stream=raw_stream0)
            del buf44
            del buf45
            buf49 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, stack_8, both_1, getitem_40, getitem_41, unbind_13, unbind_14, matmul_24], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf47, (6144, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf48, (6144, 2, 2), (4, 2, 1), 0), out=buf49)
            buf51 = empty_strided_cuda((4, 8, 3, 64, 2, 2), (6144, 768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_8, both_1, getitem_41, unbind_14, matmul_25], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_32.run(buf46, buf51, 24576, stream=raw_stream0)
            buf57 = empty_strided_cuda((4, 8, 4, 128, 2, 2, 2), (32768, 4096, 1024, 8, 4, 2, 1), torch.float32)
            buf56 = reinterpret_tensor(buf57, (4, 8, 4, 64, 2, 2, 2), (32768, 4096, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [stack_8, both_1, stack_10], Original ATen: [aten.stack, aten.view]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_stack_view_33.run(buf46, buf56, 65536, stream=raw_stream0)
            del buf46
            buf52 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, stack_8, both_1, getitem_40, getitem_41, unbind_13, unbind_14, matmul_25], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf50, (6144, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf51, (6144, 2, 2), (4, 2, 1), 0), out=buf52)
            buf53 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, stack_8, both_1, getitem_40, getitem_41, unbind_13, unbind_14, matmul_24, matmul_25, matmul_26], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf47, (6144, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf51, (6144, 2, 2), (4, 2, 1), 0), out=buf53)
            buf54 = empty_strided_cuda((6144, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, stack_8, both_1, getitem_40, getitem_41, unbind_13, unbind_14, matmul_24, matmul_25, matmul_27], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf50, (6144, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf48, (6144, 2, 2), (4, 2, 1), 0), out=buf54)
            buf55 = reinterpret_tensor(buf57, (4, 8, 4, 64, 2, 2, 2), (32768, 4096, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [matmul, matmul_1, sub_3, matmul_2, matmul_3, add_2, item, matmul_24, matmul_25, sub_9, matmul_26, matmul_27, add_8, e_2, narrow_4, evens_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_34.run(buf3, buf6, buf7, buf8, buf49, buf52, buf53, buf54, buf55, 65536, stream=raw_stream0)
            del buf3
            del buf49
            del buf52
            del buf53
            del buf54
            del buf6
            del buf7
            del buf8
            buf59 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_10, both_2, getitem_47, unbind_16, matmul_28], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_35.run(buf57, buf59, 57344, stream=raw_stream0)
            del buf55
            del buf56
            buf60 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, getitem_46, getitem_47, unbind_15, unbind_16, matmul_28], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf58, (14336, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf59, (14336, 2, 2), (4, 2, 1), 0), out=buf60)
            buf62 = empty_strided_cuda((4, 8, 7, 64, 2, 2), (14336, 1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_10, both_2, getitem_47, unbind_16, matmul_29], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_36.run(buf57, buf62, 57344, stream=raw_stream0)
            buf68 = empty_strided_cuda((4, 8, 8, 128, 2, 2, 2), (65536, 8192, 1024, 8, 4, 2, 1), torch.float32)
            buf67 = reinterpret_tensor(buf68, (4, 8, 8, 64, 2, 2, 2), (65536, 8192, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, matmul_28, matmul_29, sub_10, matmul_30, matmul_31, add_9, e_3, narrow_6, evens_3, stack_12], Original ATen: [aten.stack, aten.view, aten.sub, aten.add, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_37.run(buf57, buf67, 131072, stream=raw_stream0)
            del buf57
            buf63 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, getitem_46, getitem_47, unbind_15, unbind_16, matmul_29], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf61, (14336, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf62, (14336, 2, 2), (4, 2, 1), 0), out=buf63)
            buf64 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, getitem_46, getitem_47, unbind_15, unbind_16, matmul_28, matmul_29, matmul_30], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf58, (14336, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf62, (14336, 2, 2), (4, 2, 1), 0), out=buf64)
            buf65 = empty_strided_cuda((14336, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matrices, matrices_1, stack_10, both_2, getitem_46, getitem_47, unbind_15, unbind_16, matmul_28, matmul_29, matmul_31], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf61, (14336, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf59, (14336, 2, 2), (4, 2, 1), 0), out=buf65)
            buf66 = reinterpret_tensor(buf68, (4, 8, 8, 64, 2, 2, 2), (65536, 8192, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [matrices, matrices_1, matmul_28, matmul_29, sub_10, matmul_30, matmul_31, add_9, e_3, narrow_6, evens_3], Original ATen: [aten.stack, aten.view, aten.sub, aten.add, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_slice_stack_sub_view_38.run(buf0, buf60, buf63, buf64, buf65, buf66, 131072, stream=raw_stream0)
            del buf0
            del buf60
            del buf63
            del buf64
            del buf65
            buf69 = empty_strided_cuda((4, 8, 64, 1, 1, 1), (512, 64, 1, 1, 1, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, square, sum_1], Original ATen: [aten.stack, aten.view, aten.select, aten.pow, aten.sum]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_pow_select_stack_sum_view_39.run(buf68, buf69, 2048, 8, stream=raw_stream0)
            buf132 = empty_strided_cuda((4, 3, 64, 2, 2), (768, 256, 4, 2, 1), torch.float32)
            buf135 = empty_strided_cuda((4, 3, 64, 2, 2), (768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_83, unbind_27, matmul_52, matmul_53], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_40.run(buf68, buf69, buf132, buf135, 3072, stream=raw_stream0)
            buf70 = empty_strided_cuda((4, 4, 64, 2, 2), (1024, 256, 4, 2, 1), torch.float32)
            buf73 = empty_strided_cuda((4, 4, 64, 2, 2), (1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, unbind_17, matmul_32, matmul_33], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_41.run(buf68, buf69, buf70, buf73, 4096, stream=raw_stream0)
            buf71 = empty_strided_cuda((4, 4, 64, 2, 2), (1024, 256, 4, 2, 1), torch.float32)
            buf74 = empty_strided_cuda((4, 4, 64, 2, 2), (1024, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_54, unbind_18, matmul_32, matmul_33], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_select_slice_sqrt_stack_unbind_view_42.run(buf68, buf69, buf71, buf74, 4096, stream=raw_stream0)
            buf72 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, getitem_54, unbind_17, unbind_18, matmul_32], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf70, (1024, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf71, (1024, 2, 2), (4, 2, 1), 0), out=buf72)
            buf75 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, getitem_54, unbind_17, unbind_18, matmul_33], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf73, (1024, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf74, (1024, 2, 2), (4, 2, 1), 0), out=buf75)
            buf76 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, getitem_54, unbind_17, unbind_18, matmul_32, matmul_33, matmul_34], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf70, (1024, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf74, (1024, 2, 2), (4, 2, 1), 0), out=buf76)
            buf77 = empty_strided_cuda((1024, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, getitem_53, getitem_54, unbind_17, unbind_18, matmul_32, matmul_33, matmul_35], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf73, (1024, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf71, (1024, 2, 2), (4, 2, 1), 0), out=buf77)
            buf78 = empty_strided_cuda((4, 4, 64, 4, 2), (2048, 512, 8, 2, 1), torch.float32)
            buf79 = empty_strided_cuda((4, 4, 64, 1, 1, 1), (256, 64, 1, 1, 1, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_32, matmul_33, sub_11, matmul_34, matmul_35, add_10, stack_13, square_1, sum_2], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_pow_stack_sub_sum_view_43.run(buf72, buf75, buf76, buf77, buf78, buf79, 1024, 8, stream=raw_stream0)
            buf119 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            buf122 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_77, unbind_25, matmul_48, matmul_49], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_44.run(buf78, buf79, buf119, buf122, 1024, stream=raw_stream0)
            buf80 = empty_strided_cuda((4, 2, 64, 2, 2), (512, 256, 4, 2, 1), torch.float32)
            buf83 = empty_strided_cuda((4, 2, 64, 2, 2), (512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, unbind_19, matmul_36, matmul_37], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_45.run(buf78, buf79, buf80, buf83, 2048, stream=raw_stream0)
            buf81 = empty_strided_cuda((4, 2, 64, 2, 2), (512, 256, 4, 2, 1), torch.float32)
            buf84 = empty_strided_cuda((4, 2, 64, 2, 2), (512, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_60, unbind_20, matmul_36, matmul_37], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_46.run(buf78, buf79, buf81, buf84, 2048, stream=raw_stream0)
            buf82 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, getitem_60, unbind_19, unbind_20, matmul_36], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf80, (512, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf81, (512, 2, 2), (4, 2, 1), 0), out=buf82)
            buf85 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, getitem_60, unbind_19, unbind_20, matmul_37], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf83, (512, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf84, (512, 2, 2), (4, 2, 1), 0), out=buf85)
            buf86 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, getitem_60, unbind_19, unbind_20, matmul_36, matmul_37, matmul_38], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf80, (512, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf84, (512, 2, 2), (4, 2, 1), 0), out=buf86)
            buf87 = empty_strided_cuda((512, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, getitem_59, getitem_60, unbind_19, unbind_20, matmul_36, matmul_37, matmul_39], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf83, (512, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf81, (512, 2, 2), (4, 2, 1), 0), out=buf87)
            buf88 = reinterpret_tensor(buf77, (4, 2, 64, 4, 2), (1024, 512, 8, 2, 1), 0); del buf77  # reuse
            buf89 = empty_strided_cuda((4, 2, 64, 1, 1, 1), (128, 64, 1, 1, 1, 1), torch.float32)
            buf100 = reinterpret_tensor(buf76, (4, 2, 64, 2, 2, 2), (1024, 512, 8, 4, 2, 1), 0); del buf76  # reuse
            buf155 = reinterpret_tensor(buf75, (4, 2, 64, 2, 2, 2), (1024, 512, 8, 4, 2, 1), 0); del buf75  # reuse
            # Topologically Sorted Source Nodes: [matmul_36, matmul_37, sub_12, matmul_38, matmul_39, add_11, stack_14, square_2, sum_3, clamp_min_2, sqrt_2, item_5, div_46], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_clamp_min_div_pow_sqrt_stack_sub_sum_view_47.run(buf82, buf85, buf86, buf87, buf88, buf89, buf100, buf155, 512, 8, stream=raw_stream0)
            buf90 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            buf93 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, unbind_21, matmul_40, matmul_41], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_48.run(buf88, buf89, buf90, buf93, 1024, stream=raw_stream0)
            buf91 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            buf94 = empty_strided_cuda((4, 1, 64, 2, 2), (256, 1, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_66, unbind_22, matmul_40, matmul_41], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_clone_div_slice_sqrt_stack_unbind_49.run(buf88, buf89, buf91, buf94, 1024, stream=raw_stream0)
            buf92 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, getitem_66, unbind_21, unbind_22, matmul_40], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf90, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf91, (256, 2, 2), (4, 2, 1), 0), out=buf92)
            buf95 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, getitem_66, unbind_21, unbind_22, matmul_41], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf93, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf94, (256, 2, 2), (4, 2, 1), 0), out=buf95)
            buf96 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, getitem_66, unbind_21, unbind_22, matmul_40, matmul_41, matmul_42], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf90, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf94, (256, 2, 2), (4, 2, 1), 0), out=buf96)
            buf97 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_14, clamp_min_2, sqrt_2, item_5, getitem_65, getitem_66, unbind_21, unbind_22, matmul_40, matmul_41, matmul_43], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf93, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf91, (256, 2, 2), (4, 2, 1), 0), out=buf97)
            buf118 = reinterpret_tensor(buf72, (4, 1, 128, 2, 2, 2), (1024, 1024, 8, 4, 2, 1), 0); del buf72  # reuse
            buf116 = reinterpret_tensor(buf118, (4, 1, 64, 2, 2, 2), (1024, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [narrow_8, evens_4], Original ATen: [aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_slice_50.run(buf100, buf116, 2048, stream=raw_stream0)
            buf98 = reinterpret_tensor(buf87, (4, 1, 64, 4, 2), (512, 512, 8, 2, 1), 0); del buf87  # reuse
            buf99 = empty_strided_cuda((4, 1, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), torch.float32)
            buf101 = reinterpret_tensor(buf86, (4, 1, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), 0); del buf86  # reuse
            buf154 = reinterpret_tensor(buf85, (4, 1, 64, 2, 2, 2), (512, 512, 8, 4, 2, 1), 0); del buf85  # reuse
            buf117 = reinterpret_tensor(buf118, (4, 1, 64, 2, 2, 2), (1024, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [matmul_40, matmul_41, sub_13, matmul_42, matmul_43, add_12, stack_15, square_3, sum_4, clamp_min_3, sqrt_3, item_6, narrow_8, evens_4, stack_17, div_42], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_cat_clamp_min_div_pow_slice_sqrt_stack_sub_sum_view_51.run(buf92, buf95, buf96, buf97, buf98, buf99, buf101, buf154, buf117, 256, 8, stream=raw_stream0)
            buf120 = reinterpret_tensor(buf97, (4, 1, 64, 2, 2), (256, 1, 4, 2, 1), 0); del buf97  # reuse
            # Topologically Sorted Source Nodes: [stack_17, both_4, getitem_78, unbind_26, matmul_48], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_52.run(buf118, buf120, 1024, stream=raw_stream0)
            del buf116
            del buf117
            buf121 = buf96; del buf96  # reuse
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, getitem_77, getitem_78, unbind_25, unbind_26, matmul_48], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf119, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf120, (256, 2, 2), (4, 2, 1), 0), out=buf121)
            buf123 = reinterpret_tensor(buf95, (4, 1, 64, 2, 2), (256, 1, 4, 2, 1), 0); del buf95  # reuse
            # Topologically Sorted Source Nodes: [stack_17, both_4, getitem_78, unbind_26, matmul_49], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_53.run(buf118, buf123, 1024, stream=raw_stream0)
            buf131 = empty_strided_cuda((4, 2, 128, 2, 2, 2), (2048, 1024, 8, 4, 2, 1), torch.float32)
            buf130 = reinterpret_tensor(buf131, (4, 2, 64, 2, 2, 2), (2048, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, stack_18, clamp_min_5, sqrt_5, e_5, narrow_10, evens_5, stack_19], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_view_54.run(buf118, buf130, 4096, stream=raw_stream0)
            del buf118
            buf124 = buf92; del buf92  # reuse
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, getitem_77, getitem_78, unbind_25, unbind_26, matmul_49], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf122, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf123, (256, 2, 2), (4, 2, 1), 0), out=buf124)
            buf125 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, getitem_77, getitem_78, unbind_25, unbind_26, matmul_48, matmul_49, matmul_50], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf119, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf123, (256, 2, 2), (4, 2, 1), 0), out=buf125)
            buf126 = empty_strided_cuda((256, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_17, both_4, getitem_77, getitem_78, unbind_25, unbind_26, matmul_48, matmul_49, matmul_51], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.view, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf122, (256, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf120, (256, 2, 2), (4, 2, 1), 0), out=buf126)
            buf127 = reinterpret_tensor(buf82, (4, 1, 64, 4, 2), (512, 512, 8, 2, 1), 0); del buf82  # reuse
            buf128 = empty_strided_cuda((4, 1, 64, 1, 1, 1), (64, 64, 1, 1, 1, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_48, matmul_49, sub_15, matmul_50, matmul_51, add_14, stack_18, square_5, sum_6], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_pow_stack_sub_sum_view_55.run(buf121, buf124, buf125, buf126, buf127, buf128, 256, 8, stream=raw_stream0)
            del buf121
            del buf124
            del buf125
            buf129 = reinterpret_tensor(buf131, (4, 2, 64, 2, 2, 2), (2048, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [stack_13, clamp_min_1, sqrt_1, item_4, stack_18, clamp_min_5, sqrt_5, e_5, narrow_10, evens_5], Original ATen: [aten.stack, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_clamp_min_div_slice_sqrt_stack_56.run(buf78, buf79, buf127, buf128, buf129, 4096, stream=raw_stream0)
            buf133 = empty_strided_cuda((4, 3, 64, 2, 2), (768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_19, both_5, getitem_84, unbind_28, matmul_52], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_57.run(buf131, buf133, 3072, stream=raw_stream0)
            del buf129
            del buf130
            buf134 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, getitem_83, getitem_84, unbind_27, unbind_28, matmul_52], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf132, (768, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf133, (768, 2, 2), (4, 2, 1), 0), out=buf134)
            buf136 = empty_strided_cuda((4, 3, 64, 2, 2), (768, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_19, both_5, getitem_84, unbind_28, matmul_53], Original ATen: [aten.stack, aten.view, aten.slice, aten.unbind, aten.clone]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clone_slice_stack_unbind_view_58.run(buf131, buf136, 3072, stream=raw_stream0)
            buf144 = empty_strided_cuda((4, 4, 128, 2, 2, 2), (4096, 1024, 8, 4, 2, 1), torch.float32)
            buf143 = reinterpret_tensor(buf144, (4, 4, 64, 2, 2, 2), (4096, 1024, 8, 4, 2, 1), 512)  # alias
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, stack_20, clamp_min_6, sqrt_6, e_6, narrow_12, evens_6, stack_21], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_59.run(buf131, buf143, 8192, stream=raw_stream0)
            buf137 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, getitem_83, getitem_84, unbind_27, unbind_28, matmul_53], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf135, (768, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf136, (768, 2, 2), (4, 2, 1), 0), out=buf137)
            buf138 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, getitem_83, getitem_84, unbind_27, unbind_28, matmul_52, matmul_53, matmul_54], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf132, (768, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf136, (768, 2, 2), (4, 2, 1), 0), out=buf138)
            buf139 = empty_strided_cuda((768, 2, 2), (4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_19, both_5, getitem_83, getitem_84, unbind_27, unbind_28, matmul_52, matmul_53, matmul_55], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.unbind, aten.clone, aten._unsafe_view, aten.bmm]
            extern_kernels.bmm(reinterpret_tensor(buf135, (768, 2, 2), (4, 2, 1), 0), reinterpret_tensor(buf133, (768, 2, 2), (4, 2, 1), 0), out=buf139)
            buf140 = empty_strided_cuda((4, 3, 64, 4, 2), (1536, 512, 8, 2, 1), torch.float32)
            buf141 = empty_strided_cuda((4, 3, 64, 1, 1, 1), (192, 64, 1, 1, 1, 1), torch.float32)
            # Topologically Sorted Source Nodes: [matmul_52, matmul_53, sub_16, matmul_54, matmul_55, add_15, stack_20, square_6, sum_7], Original ATen: [aten.view, aten.sub, aten.add, aten.stack, aten.pow, aten.sum]
            raw_stream0 = get_raw_stream(0)
            triton_per_fused_add_pow_stack_sub_sum_view_60.run(buf134, buf137, buf138, buf139, buf140, buf141, 768, 8, stream=raw_stream0)
            del buf134
            del buf137
            del buf138
            del buf139
            buf142 = reinterpret_tensor(buf144, (4, 4, 64, 2, 2, 2), (4096, 1024, 8, 4, 2, 1), 0)  # alias
            # Topologically Sorted Source Nodes: [stack_12, both_3, getitem_52, clamp_min, sqrt, ends, stack_20, clamp_min_6, sqrt_6, e_6, narrow_12, evens_6], Original ATen: [aten.stack, aten.view, aten.select, aten.clamp_min, aten.sqrt, aten.div, aten.slice, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_clamp_min_div_select_slice_sqrt_stack_view_61.run(buf68, buf69, buf140, buf141, buf142, 8192, stream=raw_stream0)
            assert_size_stride(primals_3, (4, 64, 2, 2), (0, 4, 2, 1), 'input')
            primals_3 = copy_if_misaligned(primals_3)
            buf145 = empty_strided_cuda((4, 7, 64, 2, 2), (1792, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_21, both_6, initial, getitem_89, unbind_29, unbind_30, x_1, y_1, mul_8, mul_9, sub_17, sum_8, mul_10, mul_11, add_16, sum_9, stack_22], Original ATen: [aten.stack, aten.view, aten.unsqueeze, aten.slice, aten.unbind, aten.mul, aten.sub, aten.sum, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_mul_slice_stack_sub_sum_unbind_unsqueeze_view_62.run(buf144, primals_3, buf145, 7168, stream=raw_stream0)
            buf146 = reinterpret_tensor(buf131, (4, 8, 64, 2, 2), (2048, 256, 4, 2, 1), 0); del buf131  # reuse
            # Topologically Sorted Source Nodes: [initial, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, inputs], Original ATen: [aten.unsqueeze, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.cat]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_cat_clamp_min_div_pow_sqrt_sum_unsqueeze_63.run(primals_3, buf145, buf146, 8192, stream=raw_stream0)
            buf147 = empty_strided_cuda((4, 8, 16, 64, 2, 2), (32768, 4096, 256, 4, 2, 1), torch.float32)
            # Topologically Sorted Source Nodes: [stack_12, both_3, initial, square_7, sum_10, clamp_min_7, sqrt_7, truediv_7, inputs, unsqueeze_11, unbind_31, unbind_32, x_3, y_3, mul_12, mul_13, sub_18, sum_11, mul_14, mul_15, add_17, sum_12, stack_23], Original ATen: [aten.stack, aten.view, aten.unsqueeze, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div, aten.cat, aten.unbind, aten.mul, aten.sub, aten.add]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_cat_clamp_min_div_mul_pow_sqrt_stack_sub_sum_unbind_unsqueeze_view_64.run(buf68, buf146, buf147, 131072, stream=raw_stream0)
            buf149 = reinterpret_tensor(buf126, (4, 64, 2, 2), (256, 4, 2, 1), 0); del buf126  # reuse
            # Topologically Sorted Source Nodes: [flatten_7, getitem_103, square_12, sum_13, clamp_min_8, sqrt_8, truediv_11], Original ATen: [aten.view, aten.select, aten.pow, aten.sum, aten.clamp_min, aten.sqrt, aten.div]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_clamp_min_div_pow_select_sqrt_sum_view_65.run(buf147, buf149, 1024, stream=raw_stream0)
            buf148 = empty_strided_cuda((4, 128, 64, 3), (24576, 192, 3, 1), torch.float32)
            # Topologically Sorted Source Nodes: [flatten_7, flatten_8, unbind_33, square_8, square_9, upper, square_10, square_11, lower, norm, good, denom, mul_16, mul_17, add_21, mul_18, truediv_8, mul_19, mul_20, sub_19, mul_21, truediv_9, sub_20, truediv_10, where_1, stack_24], Original ATen: [aten.view, aten.unbind, aten.pow, aten.add, aten.gt, aten.scalar_tensor, aten.where, aten.mul, aten.div, aten.sub, aten.stack]
            raw_stream0 = get_raw_stream(0)
            triton_poi_fused_add_div_gt_mul_pow_scalar_tensor_stack_sub_unbind_view_where_66.run(buf147, buf148, 98304, stream=raw_stream0)
        return (buf148, buf149, primals_2, reinterpret_tensor(primals_1, (4, 128, 64, 2), (32768, 256, 4, 2), 0), reinterpret_tensor(primals_1, (4, 128, 64, 2), (32768, 256, 4, 2), 1), reinterpret_tensor(buf68, (4, 8, 64, 2, 2, 2), (65536, 8192, 8, 4, 2, 1), 7680), buf69, buf78, buf79, buf88, buf89, buf98, buf99, buf115, buf127, buf128, buf140, buf141, reinterpret_tensor(buf144, (4, 7, 64, 2, 2), (4096, 512, 8, 2, 1), 0), reinterpret_tensor(buf144, (4, 7, 64, 2, 2), (4096, 512, 8, 2, 1), 4), reinterpret_tensor(primals_3, (4, 1, 64, 1, 2), (0, 256, 4, 4, 2), 0), reinterpret_tensor(primals_3, (4, 1, 64, 1, 2), (0, 256, 4, 4, 2), 1), buf145, reinterpret_tensor(buf68, (4, 8, 16, 64, 2, 2), (65536, 8192, 512, 8, 2, 1), 0), reinterpret_tensor(buf68, (4, 8, 16, 64, 2, 2), (65536, 8192, 512, 8, 2, 1), 4), reinterpret_tensor(buf146, (4, 8, 1, 64, 1, 2), (2048, 256, 256, 4, 4, 2), 0), reinterpret_tensor(buf146, (4, 8, 1, 64, 1, 2), (2048, 256, 256, 4, 4, 2), 1), reinterpret_tensor(buf147, (4, 128, 64), (32768, 256, 4), 0), reinterpret_tensor(buf147, (4, 128, 64), (32768, 256, 4), 1), reinterpret_tensor(buf147, (4, 128, 64), (32768, 256, 4), 2), reinterpret_tensor(buf147, (4, 128, 64), (32768, 256, 4), 3), reinterpret_tensor(buf147, (4, 64, 2, 2), (32768, 4, 2, 1), 32512), reinterpret_tensor(buf135, (768, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf133, (768, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf132, (768, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf136, (768, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf122, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf120, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf119, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf123, (256, 2, 2), (4, 1, 2), 0), buf150, buf151, buf152, buf153, reinterpret_tensor(buf100, (0, 2, 2), (4, 1, 2), 1028), reinterpret_tensor(buf101, (0, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf100, (0, 2, 2), (4, 1, 2), 1024), reinterpret_tensor(buf101, (0, 2, 2), (4, 1, 2), 4), buf154, reinterpret_tensor(buf93, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf91, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf90, (256, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf94, (256, 2, 2), (4, 1, 2), 0), buf155, reinterpret_tensor(buf83, (512, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf81, (512, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf80, (512, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf84, (512, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf73, (1024, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf71, (1024, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf70, (1024, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf74, (1024, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf61, (14336, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf59, (14336, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf58, (14336, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf62, (14336, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf50, (6144, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf48, (6144, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf47, (6144, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf51, (6144, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf39, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf37, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf36, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf40, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf156, (0, 2, 2), (4, 1, 2), 1028), reinterpret_tensor(buf157, (0, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf156, (0, 2, 2), (4, 1, 2), 1024), reinterpret_tensor(buf157, (0, 2, 2), (4, 1, 2), 4), reinterpret_tensor(buf28, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf26, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf25, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf29, (2048, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf20, (4096, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf18, (4096, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf17, (4096, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf21, (4096, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf12, (8192, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf10, (8192, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf9, (8192, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf13, (8192, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf4, (16384, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf2, (16384, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf1, (16384, 2, 2), (4, 1, 2), 0), reinterpret_tensor(buf5, (16384, 2, 2), (4, 1, 2), 0), )

runner = Runner(partitions=[])
call = runner.call
recursively_apply_fns = runner.recursively_apply_fns


def get_args():
    from torch._dynamo.testing import rand_strided
    primals_1 = rand_strided((4, 128, 64, 2, 2), (32768, 256, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    primals_2 = rand_strided((4, 128, 64, 2), (16384, 128, 2, 1), device='cuda:0', dtype=torch.float32)
    primals_3 = rand_strided((4, 64, 2, 2), (0, 4, 2, 1), device='cuda:0', dtype=torch.float32)
    return [primals_1, primals_2, primals_3]


def benchmark_compiled_module(args, times=10, repeat=10):
    from torch._inductor.utils import print_performance
    fn = lambda: call(list(args))
    return print_performance(fn, times=times, repeat=repeat, device='cuda')


if __name__ == "__main__":
    from torch._inductor.wrapper_benchmark import compiled_module_main
    args = get_args()
    compiled_module_main('None', lambda times, repeat: benchmark_compiled_module(args, times=times, repeat=repeat))
