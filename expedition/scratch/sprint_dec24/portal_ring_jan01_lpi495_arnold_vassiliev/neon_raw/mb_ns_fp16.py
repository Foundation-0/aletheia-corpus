"""The fp16 Newton-Schulz iteration of Muon with power-of-two scales: a group or a wave.

What the kernels calculate
--------------------------
:func:`orthogonalize_fp16` orthogonalizes a (batch, rows, cols) stack or one
(rows, cols) matrix. :class:`GroupedNewtonSchulzFp16` does the same for each shape
group of one wave of an optimizer step, with one launch for each level over all the
groups. A tall input (rows > cols) gives the transposed view of a contiguous
(batch, cols, rows) result. Each step (a, b, c) of the schedule calculates
A = X Xᵀ, B = b·A + c·A A and X ← a·X + B X, from X0 = G / (N·margin + eps) with
margin 1.0125 and eps 1e-7. The argument ``scaling`` selects one of two scalings
(:data:`SCALINGS`):

- "default", the preset value: :data:`CLIENT_5`, the 5-step schedule of the default
  scaling, and the Frobenius norm N = ‖G‖_F, the normalization of the bf16
  iteration (``newton_schulz``). X is one fp16 tensor.
- "robust": the scaling of the Mockingbird optimizer. N = S4 = ‖G Gᵀ‖_F^½, the fp8
  split storage of X, and the schedule of the argument ``schedule``: the certified
  :data:`CERT6_ROBUST` (6 steps, the preset), ``CERT7_ROBUST`` (7 steps) or
  ``CERT8_ROBUST`` (8 steps) of ``mockingbird.schedules``, or another schedule of 1 to
  8 steps. S4 >= σ_max, thus each singular value of X0 is at most 1/margin.

The body stores X, A and B in fp16. The error of the bf16 iteration is large, and a
plain fp16 iteration can overflow. Thus each stored tensor has a power-of-two scale
for each matrix and each step, from bounds of the polynomial composition, and each
stored value is below 2^14 (``_ns16_schedule``). With the robust scaling, X also
keeps an fp8 residual: X = X̂ + 2^-6·R̂. The product of each step adds B̂₈·R̂ on the
fp8 tensor cores into the accumulator of B̂·X̂ (``_ns16_tiles``). The robust option
``residual_steps`` = k keeps the residual only in the steps 1 to k
(``_ns16_tiles.split_flags``): the steps after k have the body of the default
scaling, and for k less than the steps the output is fp32(X̂)·2^-kx. Noise of the
fp16 store of X grows by the slopes of the later steps, thus the split lowers the
error in the first steps most. The preset (``_ns16_tiles.preset_residual_steps``) is
k = 3 for CERT6_ROBUST: on 450 matrices it gave the largest error and the tail lift
of k = 6, in 11 % less time. Each other schedule has the split in each step. The
certificates assume the split in each step, thus the preset of CERT6_ROBUST is a
measurement. The contract below is for the preset k.

The contract
------------
The output has no bit relation to the bf16 iteration of ``newton_schulz``. It also
has no bit relation to a torch fp16 iteration: cuBLAS can reduce the split-k partial
sums of an fp16 GEMM in fp16, in an order that depends on the shape and the batch.
The contract of each scaling is:

1. The bits are the bits of the fp16 specification, ``ns_fp16`` of
   ``tests/common/ns_fp16_spec.py`` with the same scaling, for each GEMM class, grid
   and SM budget. The specification emulates each rounding point in fp64. Its GEMM
   accumulator is a chain of tensor-core chunks in increasing k.
2. The relative Frobenius error against an fp64 iteration with the same schedule and
   the same normalization is less than 2.5e-3 (default) or 1.5e-3 (robust, CERT6,
   CERT7 and CERT8) for each matrix of the tests: the workload shapes, partial tiles,
   square groups and short sides down to 7. For a short side of 16 or less the error
   depends more on the input: with 40 random seeds, it is at most 4.6e-3 (default)
   and 1.8e-3 (robust, CERT6).
3. A finite input gives a finite output, also for the stress matrices (rank 1, flat
   or steep spectra, magnitudes from 1e-38 to 1e36, a zero matrix). A matrix with a
   NaN or an inf gives NaN, and the other matrices keep their bits. With the default
   scaling, a matrix of rank 1 has an error near 0.1: the fp16 rounding of X adds
   small singular values, and the five steps of CLIENT_5 multiply a small singular
   value by approximately 485. The fp8 residual of the robust scaling prevents that.

The result of a matrix does not depend on the other matrices of its group, on the
other groups, on the batch, on the budget, on the partition or on the device (each
sm_90 device gives the same bits). The tests compare sub-ranges of a stack with
the full stack.

The fp8 accumulation: an exception to the fp32 accumulation rule. On sm_90 the fp8
tensor cores add with less precision than fp32, and the fp8 chain B̂₈·R̂ of the
robust scaling keeps that precision (the preset of Triton). The chain adds a
correction that is 2^-6 of X, and the contract above holds with it. A promotion
to fp32 after each 64-k step (``max_num_imprecise_acc=64``) makes the WS levels
3.8 times slower on the workload (from 20.6 ms to 79.4 ms). With it, the Triton TMA
class also gives bits that differ from the specification, because it converts B̂ to
B̂₈ in registers. Thus the kernels do not promote.

The rounding points. A product by a power of two is exact. The fp16 stores of X̂, Â
and B̂, and the fp8 stores of R̂ and B̂₈ (robust), round to nearest (fp8 with
saturation). Each epilogue with an add is one explicit FMA, fma(acc, α, fp32(β·Y)).
The scale arithmetic is fp64, one rounding for each operation. Each launch disables
FP fusion, thus the bits do not depend on the preset of Triton.

The norms. The order in which the kernels add the terms of a norm does not change
it:

- Default: ‖G‖_F² is an fp64 sum with a fixed sequence of adds. Each chunk of 4096
  values adds its squares in pairs, each lane of 1024 lanes adds its chunk sums in
  sequence, and the lanes add in pairs (``_ns16_schedule.default_schedule``). Each
  square is exact in fp64, and each add has two values that the layout does not
  change. The schedule level writes the full schedule row of each matrix.
- Robust: the bound of ‖G‖_F² that sets the step-1 scale of Â is a sum of integer
  terms in chunks of 4096 values: the ceiling of x²·2^(40 − 2e)
  (``_ns16_schedule.chunk_norm``). S4 comes from the step-1 tiles of X̂ X̂ᵀ: each
  tile adds the fixed-point terms of its entries with one int64 atomic. The step-1
  polynomial level reads the sum after the launch boundary, thus no kernel waits
  for a different CTA.

The work layout
---------------
A task is one tile of one level of one matrix. The task table is level-major. The
levels are the norm (one chunk), the schedule (one matrix), the prologue, then three
levels for each step: X̂ X̂ᵀ, the polynomial and the update. Each level is one launch
of ``ns16_level_kernel`` (``_ns16_kernel``). The launch order orders the levels.

Three GEMM classes share a level:

- WS: with ``gemm="auto"`` (the preset value) or ``gemm="ws"`` on sm_90.
  Groups with m a multiple of 64 and n a multiple of 8, at most 8 different (m, n).
  The Gluon kernels of ``_ns_ws`` (the "fp16" policy) do their GEMM levels: one more
  launch for each GEMM level. These groups have no GEMM task in the task table. With
  the robust scaling, the polynomial level stores B̂₈.
- TMA: groups with m >= 512 and n a multiple of 8, and m a multiple of 8 (default)
  or 16 (robust: the rows of the fp8 R̂ᵀ). The groups of one (m, n) share one buffer
  set (a slot, at most 4). 128-wide tiles. With the robust scaling, the update
  converts B̂ to B̂₈ in registers.
- PTR: the other groups, with pointer loads and 64-wide tiles. With the robust
  scaling, the polynomial level stores B̂₈.

The buffers of a buffer set are views of two arenas. The fp16 arena holds X̂
(2·S, m, n), Â and B̂ (S, m, m). With the robust scaling, the fp8 arena holds R̂ᵀ
(2·S, n, m) and, in the pointer and WS classes, B̂₈ (S, m, m). With the default
scaling, the fp8 arena is a small placeholder that no kernel reads. Step s reads the
half s % 2 of X̂ (and R̂ᵀ) and writes the other half.

The two arenas and the output arena are the workspace of the plan. The plan keeps
them (``workspace="plan"``, the preset value), or each call gets them in an
``NSWorkspace`` (``workspace="caller"``), as the workspace section of
``newton_schulz`` tells. The plan keeps the TMA descriptors and the WS tables for
the three addresses of the last workspace.

The input prerequisites
-----------------------
sm_90 or a subsequent architecture, for each scaling: the specification has the
bits of the wgmma chain of sm_90, and the split storage of the robust scaling uses
the fp8 tensor cores of sm_90. A CUDA tensor of 2 or 3 dimensions, fp32, bf16 or
fp16, with fewer than 2^31 elements in one matrix. A stack that is not contiguous
goes through one copy into a buffer of the plan.

The SM budget
-------------
``sm_budget`` is the number of SMs that are free for the kernels. None gives the
preset ``DEFAULT_SM_BUDGET`` (116). With a budget less than the SM count, a level has
min(tasks, budget × the CTAs that one SM holds) programs, and each program loops over
its tasks. The streaming levels (the norm and the prologue) then take their tasks
from a block queue. With the full budget, the grid of each level class comes from a
timing of the workload shapes on the H200. A WS level has min(tasks, min(budget,
SMs)) programs, one on each SM, which claim their tasks.

Free SMs for the communication: the same two choices as for the bf16 plan
(``newton_schulz``). With ``partition=True`` (the preset), a call launches inside
``mockingbird.sm_partition.partition_scope``, thus the other SMs of the device stay
empty. The copy of a stack that is not contiguous also runs inside the scope. With
``partition=False``, a call launches on the stream of the caller with the grid of
``sm_budget``, and that copy ignores the budget.

The measured cost of the partition on an H200, with a budget of 116 and against
``partition=False``, is +0.3 % to +1.6 % of the device time for the default scaling, and
+2.8 % to +3.6 % for the robust scaling. One plan call also takes 0.10 to 0.16 ms more
host time, and one call of :func:`orthogonalize_fp16` takes 0.07 ms more.

The plan build does not synchronize the host. The first call of a plan compiles
each level. After that, a call does not synchronize the host. ``warmup(freeze=
True)`` and :func:`freeze_plans` make a later new variant or a new plan raise
ValueError, and the cache of :func:`orthogonalize_fp16` keeps at most
``MAX_SINGLE_PLANS`` plans. In a CUDA graph capture, a call that needs a new input
table, a new copy buffer or a compile raises ValueError.

Public names: :func:`orthogonalize_fp16`, :func:`freeze_plans`,
:class:`GroupedNewtonSchulzFp16`, :data:`SCALINGS`, :data:`CLIENT_5`,
:data:`CERT6_ROBUST`, :data:`CERT7_ROBUST`, :data:`CERT8_ROBUST`,
:data:`MAX_SINGLE_PLANS`.
"""

from __future__ import annotations

import math
from collections import OrderedDict
from collections.abc import Sequence
from dataclasses import dataclass
from types import ModuleType
from typing import TYPE_CHECKING

import torch
import triton

from mockingbird.kernels import _ns16_kernel
from mockingbird.kernels._launch import (
    block_queue,
    borrow,
    carve,
    full_budget,
    kernel_occupancy,
    resolve_sm_budget,
    stream_grid,
    upload,
)
from mockingbird.kernels._ns16_kernel import GROUP_FIELDS, ns16_level_kernel
from mockingbird.kernels._ns16_schedule import (
    CERT6_ROBUST,
    CERT7_ROBUST,
    CERT8_ROBUST,
    CLIENT_5,
    FP32_EPS,
    FP32_MARGIN,
    MAX_STEPS,
    MIN_STEPS,
    NORM_CHUNK,
    Schedule,
    coefficient_rows,
    schedule_width,
)
from mockingbird.kernels._ns16_tiles import (
    check_residual_steps,
    preset_residual_steps,
    split_flags,
)
from mockingbird.kernels.newton_schulz import (
    GEMM_CHOICES,
    NSGroupSpec,
    NSWorkspace,
    _check_call_workspace,
    _check_matrix,
    _check_specs,
    _check_workspace_buffers,
    _check_workspace_choice,
    _Launch,
    _output_layout,
    _refuse_in_capture,
    _ws_module,
)
from mockingbird.sm_partition import partition_scope

if TYPE_CHECKING:
    # The WS module imports Gluon: the plan imports it only for gemm "ws" or "auto".
    from mockingbird.kernels._ns_ws import Fp16Tables, WSLevels

__all__ = [
    "CERT6_ROBUST",
    "CERT7_ROBUST",
    "CERT8_ROBUST",
    "CLIENT_5",
    "MAX_SINGLE_PLANS",
    "SCALINGS",
    "GroupedNewtonSchulzFp16",
    "freeze_plans",
    "orthogonalize_fp16",
]

# ── Constants ───────────────────────────────────────────────────────────────

#: The values of the argument ``scaling``: "default" (the preset value) and
#: "robust" (the module docstring).
SCALINGS = ("default", "robust")
# The schedule of each scaling.
_SCHEDULES: dict[str, Schedule] = {"default": CLIENT_5, "robust": CERT6_ROBUST}
_INPUT_DTYPES = (torch.float32, torch.bfloat16, torch.float16)
_OUTPUT_DTYPES = (torch.float32, torch.float16, torch.bfloat16)
# The wgmma instructions of the bit contract, and the fp8 tensor cores of the split
# storage.
_MIN_CAPABILITY = (9, 0)

# Integer copies of the constants of the level kernel, for the host code.
CLASS_PTR = int(_ns16_kernel.CLASS_PTR)
CLASS_TMA = int(_ns16_kernel.CLASS_TMA)
CLASS_WS = int(_ns16_kernel.CLASS_WS)
CLASS_NAMES = {CLASS_PTR: "ptr", CLASS_TMA: "tma", CLASS_WS: "ws"}
PHASE_NORM = int(_ns16_kernel.PHASE_NORM)
PHASE_SCHEDULE = int(_ns16_kernel.PHASE_SCHEDULE)
PHASE_PROLOGUE = int(_ns16_kernel.PHASE_PROLOGUE)
PHASE_GRAM = int(_ns16_kernel.PHASE_GRAM)
PHASE_POLYNOMIAL = int(_ns16_kernel.PHASE_POLYNOMIAL)
PHASE_UPDATE = int(_ns16_kernel.PHASE_UPDATE)
FIRST_GEMM_LEVEL = int(_ns16_kernel.FIRST_GEMM_LEVEL)
LEVEL_NORM = 0
MAX_SLOTS = 4
# The TMA class: the smallest m, and the multiples of m and of n. A TMA row has a
# multiple of 16 bytes: 8 fp16 values of X̂, Â and B̂, or 16 fp8 values of the R̂ᵀ of
# the split storage.
_TMA_MIN_ROWS = 512
_TMA_ROWS_MULTIPLE_SPLIT = 16
_TMA_ROWS_MULTIPLE = 8
_TMA_COLS_MULTIPLE = 8

# The tiles. PTR_TILES and TMA_TILES: (syrk block, syrk k block, update m, update n,
# update k, update group, update stages). The pointer loops use the stages of the
# kernel. No tile, warp or stage count changes the bits, if the update tile has at
# least 64 rows: a smaller tile compiles the fp8 product to mma.sync, whose
# accumulator gives other bits than the wgmma chain of the specification. The TMA
# update tile spills registers, but a timing shows that it is faster than the update
# tiles 128 × 128 and 64 × 256, which do not spill.
_PRO_TILE = (64, 64)
_PTR_TILES = (64, 64, 64, 128, 64, 8, 0)
_TMA_TILES = (128, 64, 128, 256, 64, 8, 3)
_GEMM_WARPS = 8
_STREAMING_WARPS = 4
_NUM_STAGES = 3
# The register limit of the two step-1 syrk levels in a plan with a TMA slot: it
# keeps two CTAs on each SM. A timing shows that the limit does not make the levels
# slower.
_FIRST_STEP_TMA_REGISTERS = 128
# The streaming phases take one task for each claim of the block queue.
_STREAMING_PHASES = (PHASE_NORM, PHASE_PROLOGUE)
_QUEUE_CHUNK = 1
# The grid at the full budget, from a timing of the workload shapes on the H200. A
# level with a tile loop has the grid of ``stream_grid``. The other levels have one
# program for each task.
_STREAMING_TILE_LOOP = False
_PTR_GEMM_TILE_LOOP = True
_TMA_GEMM_TILE_LOOP = False


# ── Checks ──────────────────────────────────────────────────────────────────


def _check_scaling(scaling: object) -> str:
    """Give the scaling of a plan or a call after its check.

    Raises:
        ValueError: If ``scaling`` is not "default" or "robust"
    """
    if not isinstance(scaling, str) or scaling not in SCALINGS:
        raise ValueError(
            f"scaling must be 'default' or 'robust', got {scaling!r}. Give "
            "'default' for the Frobenius norm and the 5-step schedule, or 'robust' "
            "for the scaling of the Mockingbird optimizer"
        )
    return scaling


def _check_gemm(gemm: object) -> None:
    """Do a check of the GEMM levels of a plan or a call.

    Raises:
        ValueError: If ``gemm`` is not one of GEMM_CHOICES
    """
    if gemm not in GEMM_CHOICES:
        raise ValueError(
            f"gemm must be one of {GEMM_CHOICES}, got {gemm!r}. Use 'triton' for "
            "the Triton levels"
        )


def _check_schedule(scaling: str, schedule: object) -> Schedule:
    """Give the schedule of a plan or a call after its check, as a tuple of tuples.

    None gives the schedule of the scaling (``_SCHEDULES``). The robust scaling also
    takes a sequence of MIN_STEPS to MAX_STEPS steps (a, b, c) of finite numbers. The
    default scaling has the schedule CLIENT_5 only. O(steps).

    Raises:
        ValueError: If the schedule is not valid for the scaling
    """
    if schedule is None:
        return _SCHEDULES[scaling]
    if scaling != "robust":
        raise ValueError(
            f"schedule is an option of the robust scaling, got {schedule!r} with "
            "scaling='default'. Give None for CLIENT_5"
        )
    message = (
        f"schedule must be a sequence of {MIN_STEPS} to {MAX_STEPS} steps (a, b, c) "
        f"of finite numbers, got {schedule!r}. Give a schedule of "
        "mockingbird.schedules, such as CERT7_ROBUST"
    )
    if not isinstance(schedule, Sequence):
        raise ValueError(message)
    try:
        steps = [tuple(float(value) for value in step) for step in schedule]
    except (TypeError, ValueError):
        raise ValueError(message) from None
    valid_steps = all(
        len(step) == 3 and all(math.isfinite(value) for value in step) for step in steps
    )
    if not (MIN_STEPS <= len(steps) <= MAX_STEPS and valid_steps):
        raise ValueError(message)
    return tuple((a, b, c) for a, b, c in steps)


def _check_residual_option(
    scaling: str, residual_steps: object, schedule: Schedule
) -> int | None:
    """Give the residual steps of a plan or a call after their check.

    The robust scaling: an int from 0 to the steps of ``schedule`` (a checked value of
    :func:`_check_schedule`), and None gives the preset of the schedule
    (``_ns16_tiles.preset_residual_steps``). The default scaling has no split storage:
    None only, and the result is None.

    Raises:
        ValueError: If the value is not valid for the scaling
    """
    if scaling == "robust":
        return check_residual_steps(
            residual_steps, len(schedule), preset_residual_steps(schedule)
        )
    if residual_steps is not None:
        raise ValueError(
            "residual_steps is an option of the robust scaling, got "
            f"{residual_steps!r} with scaling='default'. Give None"
        )
    return None


def _check_device(device: torch.device, specs: Sequence[NSGroupSpec]) -> None:
    """Do a check of the device: a CUDA device of sm_90 or a subsequent version.

    Raises:
        ValueError: If the device is not CUDA, or if it is older than sm_90
    """
    if device.type != "cuda":
        raise ValueError(
            f"the fp16 Newton-Schulz kernels run only on a CUDA device, got {device}. "
            "Use the torch path of the caller for a different device"
        )
    capability = torch.cuda.get_device_capability(device)
    if capability < _MIN_CAPABILITY:
        groups = ", ".join(
            f"{spec.rows} x {spec.cols} (batch {spec.batch})" for spec in specs
        )
        raise ValueError(
            "the fp16 kernels use the wgmma instructions of sm_90 for each scaling, "
            "and the fp8 tensor cores of sm_90 for the robust scaling, but "
            f"{device} is sm_{capability[0]}{capability[1]}. No group can run them: "
            f"{groups}. Use an sm_90 device, or the bf16 iteration"
        )


def _check_input(G: object) -> None:
    """Do a check of the input of :func:`orthogonalize_fp16` before an allocation.

    Raises:
        ValueError: If G is not a CUDA tensor of 2 or 3 dimensions, fp32, bf16 or
            fp16, if it is empty, or if one matrix is too large
    """
    if not isinstance(G, torch.Tensor):
        raise ValueError(f"G must be a torch.Tensor, got {type(G).__name__}")
    if G.device.type != "cuda":
        raise ValueError(
            f"G is on {G.device}, but the kernels take only a CUDA tensor. Use the "
            "torch path of the caller for a tensor on a different device"
        )
    if G.ndim not in (2, 3):
        raise ValueError(
            f"G must have 2 or 3 dimensions, got shape {tuple(G.shape)}. Give one "
            "matrix (rows, cols) or one stack (batch, rows, cols)"
        )
    if G.dtype not in _INPUT_DTYPES:
        raise ValueError(
            f"G must be fp32, bf16 or fp16, got {G.dtype}. Convert G to one of them"
        )
    if G.ndim == 3 and G.shape[0] < 1:
        raise ValueError(f"G has a batch of {G.shape[0]}. Give at least one matrix")
    _check_matrix(G.shape[-2], G.shape[-1])


def _check_dtypes(g_dtype: torch.dtype, out_dtype: torch.dtype) -> None:
    """Do a check of the input and output dtypes of a plan.

    Raises:
        ValueError: If a dtype is not one of the supported dtypes
    """
    if g_dtype not in _INPUT_DTYPES:
        raise ValueError(
            f"g_dtype must be fp32, bf16 or fp16, got {g_dtype}. Give one of them"
        )
    if out_dtype not in _OUTPUT_DTYPES:
        raise ValueError(
            f"out_dtype must be fp32, fp16 or bf16, got {out_dtype}. Give one of them"
        )


def _resolve_device(device: torch.device | str | int) -> torch.device:
    """Give the device with its index: the current CUDA device for "cuda"."""
    device = torch.device(device)
    if device.type == "cuda" and device.index is None:
        device = torch.device("cuda", torch.cuda.current_device())
    return device


# ── The plan ────────────────────────────────────────────────────────────────


@dataclass
class _Group:
    """The host record of one group: shape and place in the buffers."""

    index: int
    spec: NSGroupSpec
    rows: int
    cols: int
    transposed: bool
    gemm_class: int = CLASS_PTR
    slot: int = -1
    slot_offset: int = 0
    matrix_base: int = 0

    @property
    def slot_key(self) -> tuple[int, int]:
        """Give the key of the buffer set: (TMA or WS, slot) or (PTR, spec index)."""
        if self.gemm_class in (CLASS_TMA, CLASS_WS):
            return (self.gemm_class, self.slot)
        return (CLASS_PTR, self.index)

    @property
    def stack_shape(self) -> tuple[int, int, int]:
        """Give the shape of the input stack: (batch, rows, cols) of the spec."""
        return (self.spec.batch, self.spec.rows, self.spec.cols)


@dataclass(frozen=True)
class _Descriptors:
    """The TMA descriptors of one set of arenas: of the TMA slots and of the WS slots.

    ``tma`` has one tuple for each TMA slot (``_ns16_kernel.SLOT_DESCRIPTORS``), the
    argument of the level kernel. ``ws`` holds the descriptors of the WS slots
    (``_ns_ws.WSLevels.descriptors``) and ``ws_tables`` the tables and the arenas of
    the WS kernels, or None for a plan with no WS group.
    """

    tma: tuple
    ws: dict | None
    ws_tables: Fp16Tables | None


class _Fp16Plan:
    """The tables, the scratch and the launch lists of one set of shape groups.

    The plan holds no arena: the caller gives the fp16, fp8 and output arenas of each
    call. :class:`GroupedNewtonSchulzFp16` keeps them (``workspace="plan"``) or gets
    them from each call (``workspace="caller"``), and :func:`orthogonalize_fp16`
    allocates them for each call. The scratch (chunk sums, schedule, S4 sums, block
    queue, copies of strided inputs) belongs to the plan, thus two calls of one plan
    must not run at the same time on two streams.
    """

    def __init__(
        self,
        specs: Sequence[NSGroupSpec],
        g_dtype: torch.dtype,
        out_dtype: torch.dtype,
        scaling: str,
        sm_budget: int,
        device: torch.device,
        gemm: str = "auto",
        partition: bool = True,
        residual_steps: int | None = None,
        schedule: Schedule | None = None,
    ) -> None:
        """Assign the classes, carve the buffers and build the tables.

        ``scaling`` is a value of SCALINGS and ``gemm`` a value of GEMM_CHOICES
        (``GroupedNewtonSchulzFp16``). ``sm_budget`` and ``partition`` go to the scope
        of each call, and the grids come from the SM count of that scope.
        ``schedule`` is a checked value (``_check_schedule``), None for the schedule of
        the scaling. ``residual_steps`` is a checked value
        (``_check_residual_option``): the robust steps with the split storage, None
        for the preset of the schedule. No host synchronization. O(groups·levels) host
        work, and O(tasks of one step) for the WS records.
        """
        ws_module = _ws_module(gemm, device)
        self.gemm = gemm
        # After a freeze, a call that needs a new compiled variant raises.
        self.frozen = False
        # The robust scaling: the S4 norm and the split storage of X.
        self.robust = scaling == "robust"
        self.device = device
        self.g_dtype = g_dtype
        self.out_dtype = out_dtype
        self.schedule = _SCHEDULES[scaling] if schedule is None else schedule
        self.steps = len(self.schedule)
        # The steps with the split storage (``split_flags``): 0 for the default scaling.
        self.residual_steps = (
            check_residual_steps(
                residual_steps, self.steps, preset_residual_steps(self.schedule)
            )
            if self.robust
            else 0
        )
        self.levels = FIRST_GEMM_LEVEL + 3 * self.steps
        self.width = schedule_width(self.steps)
        self.scope_budget = sm_budget
        self.partition = partition
        with partition_scope(sm_budget, device, partition) as sm_count:
            self.sm_budget = sm_count
        self.full = full_budget(self.sm_budget, device)
        self.groups: list[_Group] = []
        for index, spec in enumerate(specs):
            transposed = spec.rows > spec.cols
            rows, cols = (
                (spec.cols, spec.rows) if transposed else (spec.rows, spec.cols)
            )
            self.groups.append(_Group(index, spec, rows, cols, transposed))
        self._assign_slots(ws_module)
        self._carve()
        self._build_tables()
        self.ws = self._build_ws(ws_module)
        self.input_table: torch.Tensor | None = None
        self._input_key: tuple | None = None
        self._g_hint = False
        self._staging: dict[int, torch.Tensor] = {}
        self._launches: dict[tuple, list[_Launch]] = {}

    # ── Layout ──

    def _assign_slots(self, ws_module: ModuleType | None) -> None:
        """Put each group into the WS, TMA or PTR class, with a slot for each (m, n).

        With ``ws_module``, each group that the WS kernels accept goes into the WS
        class first (``_ns_ws.eligible``). For "auto", only if
        ``_ns_ws.auto_uses_ws`` gives True for the plan. The groups go in the order
        WS and TMA first, then larger m and n: the long tiles come first in each
        level, and the short tiles fill its end. O(groups).
        """
        uses_ws = ws_module is not None and (
            self.gemm == "ws"
            or ws_module.auto_uses_ws(
                [(group.rows, group.cols, group.spec.batch) for group in self.groups],
                "fp16",
            )
        )
        slots: dict[tuple[int, int], int] = {}
        ws_slots: dict[tuple[int, int], int] = {}
        rows_multiple = _TMA_ROWS_MULTIPLE_SPLIT if self.robust else _TMA_ROWS_MULTIPLE
        for group in self.groups:
            shape = (group.rows, group.cols)
            if (
                uses_ws
                and ws_module.eligible(group.rows, group.cols)
                and (shape in ws_slots or len(ws_slots) < ws_module.MAX_WS_SLOTS)
            ):
                group.gemm_class = CLASS_WS
                group.slot = ws_slots.setdefault(shape, len(ws_slots))
                continue
            eligible = (
                group.rows >= _TMA_MIN_ROWS
                and group.rows % rows_multiple == 0
                and group.cols % _TMA_COLS_MULTIPLE == 0
                and (shape in slots or len(slots) < MAX_SLOTS)
            )
            if eligible:
                group.gemm_class = CLASS_TMA
                group.slot = slots.setdefault(shape, len(slots))
        self.num_slots = len(slots)
        self.num_ws_slots = len(ws_slots)
        self.groups.sort(
            key=lambda group: (group.gemm_class == CLASS_PTR, -group.rows, -group.cols)
        )
        matrices = 0
        for group in self.groups:
            group.matrix_base = matrices
            matrices += group.spec.batch
        self.num_matrices = matrices

    def _carve(self) -> None:
        """Give each buffer set its fp16 and fp8 buffers, and each group its output.

        The default scaling has no fp8 buffer: its fp8 arena is a placeholder of
        ARENA_ALIGN values that no kernel reads, and each fp8 offset is 0. O(groups).
        """
        members: dict[tuple[int, int], list[_Group]] = {}
        for group in self.groups:
            members.setdefault(group.slot_key, []).append(group)
        sizes: list[int] = []
        sizes8: list[int] = []
        self._slot_batch: dict[tuple[int, int], int] = {}
        keys = list(members)
        for key in keys:
            rows, cols = members[key][0].rows, members[key][0].cols
            count = 0
            for group in members[key]:
                group.slot_offset = count
                count += group.spec.batch
            self._slot_batch[key] = count
            sizes += [2 * count * rows * cols, count * rows * rows, count * rows * rows]
            if self.robust:
                # The TMA class converts B̂ to B̂₈ in registers: it stores no B̂₈.
                b8_size = count * rows * rows if key[0] != CLASS_TMA else 0
                sizes8 += [2 * count * rows * cols, b8_size]
        offsets, self.arena_size = carve(sizes)
        offsets8, self.arena8_size = carve(sizes8)
        if not self.robust:
            offsets8 = [0, 0] * len(keys)
        self._buffer_offsets = {
            key: tuple(offsets[3 * position : 3 * position + 3])
            for position, key in enumerate(keys)
        }
        self._buffer8_offsets = {
            key: tuple(offsets8[2 * position : 2 * position + 2])
            for position, key in enumerate(keys)
        }
        self.by_index = sorted(self.groups, key=lambda group: group.index)
        out_sizes = [
            group.spec.batch * group.rows * group.cols for group in self.by_index
        ]
        out_offsets, self.out_size = carve(out_sizes)
        pairs = list(zip(self.by_index, out_offsets, strict=True))
        self._out_offsets = {group.index: offset for group, offset in pairs}
        self._out_layouts = [_output_layout(group, offset) for group, offset in pairs]

    def _group_row(
        self, group: _Group, part_offset: int
    ) -> tuple[list[int], list[int]]:
        """Give the table row of a group and its tasks in each level. O(levels).

        A group of the WS class has no GEMM task in this table: the WS kernels do
        its GEMM levels.
        """
        is_tma = group.gemm_class != CLASS_PTR
        tiles = _TMA_TILES if is_tma else _PTR_TILES
        blocks = triton.cdiv(group.rows, tiles[0])
        syrk_tiles = blocks * (blocks + 1) // 2
        update_rows = triton.cdiv(group.rows, tiles[2])
        update_cols = triton.cdiv(group.cols, tiles[3])
        prologue_cols = triton.cdiv(group.cols, _PRO_TILE[1])
        prologue_tiles = triton.cdiv(group.rows, _PRO_TILE[0]) * prologue_cols
        norm_chunks = triton.cdiv(group.rows * group.cols, NORM_CHUNK)
        x_offset, a_offset, b_offset = self._buffer_offsets[group.slot_key]
        rt_offset, b8_offset = self._buffer8_offsets[group.slot_key]
        values = {
            "rows": group.rows,
            "cols": group.cols,
            "rows16": group.rows // 16,
            "cols16": group.cols // 16,
            "batch": group.spec.batch,
            "matrix_base": group.matrix_base,
            "transposed": int(group.transposed),
            "gemm_class": group.gemm_class,
            "slot": max(group.slot, 0),
            "slot_offset": group.slot_offset,
            "slot_batch": self._slot_batch[group.slot_key],
            "norm_chunks": norm_chunks,
            "part_offset": part_offset,
            "prologue_tiles": prologue_tiles,
            "prologue_cols": prologue_cols,
            "syrk_tiles": syrk_tiles,
            "update_tiles": update_rows * update_cols,
            "update_rows": update_rows,
            "update_cols": update_cols,
            "x16": x_offset // 16,
            "a16": a_offset // 16,
            "b16": b_offset // 16,
            "rt16": rt_offset // 16,
            "b8_16": b8_offset // 16,
            "out16": self._out_offsets[group.index] // 16,
        }
        per_matrix = [norm_chunks, 1, prologue_tiles]
        if group.gemm_class == CLASS_WS:
            per_matrix += [0, 0, 0] * self.steps
        else:
            per_matrix += [syrk_tiles, syrk_tiles, update_rows * update_cols] * (
                self.steps
            )
        tasks = [group.spec.batch * count for count in per_matrix]
        return [values[name] for name in GROUP_FIELDS], tasks

    def _build_tables(self) -> None:
        """Build and upload the group, level, segment and coefficient tables.

        Also make the scratch. O(groups·levels) host work and one copy of each table
        to the device.

        Raises:
            ValueError: If the plan has 2^31 tasks or more
        """
        rows_table = []
        tasks_by_level = []
        part_offset = 0
        for group in self.groups:
            row, tasks = self._group_row(group, part_offset)
            rows_table.append(row)
            tasks_by_level.append(tasks)
            part_offset += tasks[LEVEL_NORM]
        level_first = [0] * (self.levels + 1)
        segments = [[0] * len(self.groups) for _ in range(self.levels)]
        position = 0
        for level in range(self.levels):
            level_first[level] = position
            for column, tasks in enumerate(tasks_by_level):
                segments[level][column] = position
                position += tasks[level]
        level_first[self.levels] = position
        if position >= 2**31:
            raise ValueError(
                f"the plan has {position} tasks, more than the int32 range of the "
                "kernel. Divide the groups between two plans"
            )
        self._level_first = level_first
        device = self.device
        self.group_table = upload(torch.tensor(rows_table, dtype=torch.int64), device)
        self.level_table = upload(torch.tensor(level_first, dtype=torch.int32), device)
        self.segment_table = upload(torch.tensor(segments, dtype=torch.int32), device)
        coefficients = coefficient_rows(self.schedule)
        self.coef = upload(torch.tensor(coefficients, dtype=torch.float64), device)
        matrices = max(self.num_matrices, 1)
        self.schedule_table = torch.empty(
            matrices * self.width, dtype=torch.float32, device=device
        )
        self.s4 = torch.empty(matrices, dtype=torch.int64, device=device)
        chunks = max(part_offset, 1)
        self.part_max = torch.empty(chunks, dtype=torch.float32, device=device)
        # The chunk sums: int64 fixed point (robust) or fp64 (default).
        sum_dtype = torch.int64 if self.robust else torch.float64
        self.part_sum = torch.empty(chunks, dtype=sum_dtype, device=device)
        self.queue = block_queue(device)
        self.hints = all(
            group.rows % 16 == 0 and group.cols % 16 == 0 for group in self.groups
        )

    def _build_ws(self, ws_module: ModuleType | None) -> WSLevels | None:
        """Give the WS levels of the groups of the WS class, or None if it is empty.

        Each WS group gets its row in the group table and its place in its slot.
        O(tasks of one step).
        """
        if ws_module is None or not self.num_ws_slots:
            return None
        groups = [
            ws_module.WSGroup(
                row=position,
                rows=group.rows,
                cols=group.cols,
                batch=group.spec.batch,
                slot=group.slot,
                slot_offset=group.slot_offset,
                slot_batch=self._slot_batch[group.slot_key],
                split=False,
                update=True,
            )
            for position, group in enumerate(self.groups)
            if group.gemm_class == CLASS_WS
        ]
        return ws_module.WSLevels(
            groups,
            self.sm_budget,
            self.device,
            policy="fp16",
            steps=self.steps,
            robust=self.robust,
            residual_steps=self.residual_steps,
        )

    def device_tensors(self) -> list[torch.Tensor]:
        """Give the device tensors that the plan keeps: tables, scratch, WS records.

        The input table is in the list after the first call, and the copy of the
        stack of a group after its first strided input. O(groups).
        """
        tensors = [
            self.group_table,
            self.level_table,
            self.segment_table,
            self.coef,
            self.schedule_table,
            self.s4,
            self.part_max,
            self.part_sum,
            self.queue,
            *self._staging.values(),
        ]
        if self.input_table is not None:
            tensors.append(self.input_table)
        if self.ws is not None:
            tensors += self.ws.device_tensors()
        return tensors

    def device_bytes(self) -> int:
        """Give the bytes of :meth:`device_tensors` after the first call. O(groups)."""
        held = sum(tensor.nbytes for tensor in self.device_tensors())
        if self.input_table is None:
            held += len(self.groups) * 8
        return held

    def descriptors(
        self, arena: torch.Tensor, arena8: torch.Tensor, out_arena: torch.Tensor
    ) -> _Descriptors:
        """Give the TMA descriptors of the TMA and WS slots of the arenas. O(slots).

        A descriptor holds the address of its buffer, thus a different arena must
        have its own descriptors. With WS groups, the result also holds the tables
        and the arenas of the WS kernels.
        """
        ws_descriptors = ws_tables = None
        if self.ws is not None:
            buffers = []
            for slot in range(self.num_ws_slots):
                group = self._first_in_slot(CLASS_WS, slot)
                views = self.slot_views(arena, group)
                if self.robust:
                    views += (self.rt_view(arena8, group), self.b8_view(arena8, group))
                buffers.append(views)
            ws_descriptors = self.ws.descriptors(buffers)
            ws_tables = self._ws_tables(arena, arena8, out_arena)
        return _Descriptors(
            self._tma_descriptors(arena, arena8), ws_descriptors, ws_tables
        )

    def _ws_tables(
        self, arena: torch.Tensor, arena8: torch.Tensor, out_arena: torch.Tensor
    ) -> Fp16Tables:
        """Give the tables and the arenas that the WS kernels read (``Fp16Tables``)."""
        from mockingbird.kernels._ns_ws import Fp16Tables

        return Fp16Tables(
            group_table=self.group_table,
            arena=arena,
            arena8=arena8,
            out_arena=out_arena,
            schedule=self.schedule_table,
            s4=self.s4,
            coef=self.coef,
            margin=FP32_MARGIN,
            eps=FP32_EPS,
        )

    def _first_in_slot(self, gemm_class: int, slot: int) -> _Group:
        """Give the first group of slot ``slot`` of a class. O(groups)."""
        return next(
            member
            for member in self.groups
            if member.gemm_class == gemm_class and member.slot == slot
        )

    def _tma_descriptors(self, arena: torch.Tensor, arena8: torch.Tensor) -> tuple:
        """Give the TMA descriptor tuple of each TMA slot of the arenas. O(slots).

        The members are ``_ns16_kernel.SLOT_DESCRIPTORS``. The default scaling has no
        R̂ᵀ: its "update_rt" member is a copy of "update_x", which no kernel reads. A
        plan with no TMA slot gives an empty tuple.
        """
        if not self.num_slots:
            return ()
        from triton.tools.tensor_descriptor import TensorDescriptor

        syrk_block = [1, _TMA_TILES[0], _TMA_TILES[1]]
        b_block = [1, _TMA_TILES[2], _TMA_TILES[4]]
        x_block = [1, _TMA_TILES[4], _TMA_TILES[3]]
        rt_block = [1, _TMA_TILES[3], _TMA_TILES[4]]
        per_slot = []
        for slot in range(self.num_slots):
            group = self._first_in_slot(CLASS_TMA, slot)
            x_buffer, a_buffer, b_buffer = self.slot_views(arena, group)
            update_x = TensorDescriptor.from_tensor(x_buffer, x_block)
            if self.robust:
                rt_buffer = self.rt_view(arena8, group)
                update_rt = TensorDescriptor.from_tensor(rt_buffer, rt_block)
            else:
                update_rt = update_x
            per_slot.append(
                (
                    TensorDescriptor.from_tensor(x_buffer, syrk_block),
                    update_x,
                    TensorDescriptor.from_tensor(a_buffer, syrk_block),
                    TensorDescriptor.from_tensor(b_buffer, b_block),
                    update_rt,
                )
            )
        return tuple(per_slot)

    def slot_views(
        self, arena: torch.Tensor, group: _Group
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Give the X̂, Â and B̂ buffers of the buffer set of ``group``."""
        slot_batch = self._slot_batch[group.slot_key]
        x_offset, a_offset, b_offset = self._buffer_offsets[group.slot_key]
        rows, cols = group.rows, group.cols
        x_size, square_size = 2 * slot_batch * rows * cols, slot_batch * rows * rows
        return (
            arena[x_offset : x_offset + x_size].view(2 * slot_batch, rows, cols),
            arena[a_offset : a_offset + square_size].view(slot_batch, rows, rows),
            arena[b_offset : b_offset + square_size].view(slot_batch, rows, rows),
        )

    def _check_split(self, buffer: str) -> None:
        """Do a check of the scaling before a view of the fp8 arena.

        Raises:
            ValueError: If the plan has the default scaling, which has no fp8 buffer
        """
        if not self.robust:
            raise ValueError(
                f"the default scaling has no split storage, thus no {buffer} buffer. "
                "Ask for it in a plan of the robust scaling"
            )

    def rt_view(self, arena8: torch.Tensor, group: _Group) -> torch.Tensor:
        """Give the R̂ᵀ buffer (2·S, n, m) of the buffer set of ``group``.

        Raises:
            ValueError: If the plan has the default scaling
        """
        self._check_split("R̂ᵀ")
        slot_batch = self._slot_batch[group.slot_key]
        rt_offset, _ = self._buffer8_offsets[group.slot_key]
        size = 2 * slot_batch * group.rows * group.cols
        return arena8[rt_offset : rt_offset + size].view(
            2 * slot_batch, group.cols, group.rows
        )

    def b8_view(self, arena8: torch.Tensor, group: _Group) -> torch.Tensor:
        """Give the B̂₈ buffer (S, m, m) of the buffer set of a PTR or WS ``group``.

        Raises:
            ValueError: If the plan has the default scaling, or if the group is in
                the TMA class, which stores no B̂₈
        """
        self._check_split("B̂₈")
        if group.gemm_class == CLASS_TMA:
            raise ValueError(
                f"the {group.rows} x {group.cols} group is in the TMA class, which "
                "stores no B̂₈. Ask for the B̂₈ of a PTR or WS group"
            )
        slot_batch = self._slot_batch[group.slot_key]
        _, b8_offset = self._buffer8_offsets[group.slot_key]
        size = slot_batch * group.rows * group.rows
        return arena8[b8_offset : b8_offset + size].view(
            slot_batch, group.rows, group.rows
        )

    def outputs(self, out_arena: torch.Tensor) -> list[torch.Tensor]:
        """Give the output of each group in the layout of the input, in spec order.

        A tall group gives the transposed view of a contiguous (batch, m, n) tensor,
        and a 2-D group gives a 2-D view (``newton_schulz._output_layout``). Each
        output is one ``as_strided`` view of ``out_arena``. O(groups).
        """
        start = out_arena.storage_offset()
        return [
            out_arena.as_strided(size, stride, start + offset)
            for size, stride, offset in self._out_layouts
        ]

    # ── Inputs ──

    def _stack(self, group: _Group, tensor: torch.Tensor) -> torch.Tensor:
        """Give the contiguous (batch, rows, cols) stack of one input.

        An input that is not contiguous gives a buffer of the plan, thus its address
        stays the same from call to call (also in a CUDA graph).
        :meth:`_copy_inputs` fills that buffer. O(1).
        """
        stack = tensor.unsqueeze(0) if group.spec.two_d else tensor
        if stack.is_contiguous():
            return stack
        staging = self._staging.get(group.index)
        if staging is None:
            _refuse_in_capture(
                "an input is not contiguous, and the plan must allocate the buffer "
                "of its copy"
            )
            staging = torch.empty(
                group.stack_shape, dtype=stack.dtype, device=stack.device
            )
            self._staging[group.index] = staging
        return staging

    def _copy_inputs(self, inputs: Sequence[torch.Tensor]) -> None:
        """Copy each input that is not contiguous into its buffer of the plan.

        O(elements) device work for such an input.
        """
        for index, staging in self._staging.items():
            tensor = inputs[index]
            stack = tensor.unsqueeze(0) if tensor.ndim == 2 else tensor
            if not stack.is_contiguous():
                staging.copy_(stack)

    def _set_inputs(self, inputs: Sequence[torch.Tensor]) -> torch.Tensor:
        """Upload the input table if the inputs changed, and give the base input.

        The table holds the element offset of each stack from the stack of the first
        group in table order. Its content depends only on these values, and the key
        holds all of them, thus an address that comes back after a free gives a
        correct table. The method also sets the alignment hint. O(groups).
        """
        stacks = [self._stack(group, inputs[group.index]) for group in self.groups]
        base = stacks[0]
        base_address = base.data_ptr()
        size = base.element_size()
        offsets = [(stack.data_ptr() - base_address) // size for stack in stacks]
        hint = all(offset % 16 == 0 for offset in offsets) and all(
            (group.rows * group.cols) % 16 == 0 for group in self.groups
        )
        key = (tuple(offsets), hint)
        if key != self._input_key:
            _refuse_in_capture(
                "the inputs have different addresses than in the last call, thus "
                "the plan must upload a new input table"
            )
            values = [offset // 16 for offset in offsets] if hint else offsets
            table = torch.tensor(values, dtype=torch.int64)
            self.input_table = upload(table, self.device)
            self._input_key = key
            self._g_hint = hint
        return base

    # ── Launches ──

    def _meta(self, phase: int, level: int, queue_chunk: int) -> dict:
        """Give the compile-time parameters of one level launch.

        FIRST_STEP (the S4 code of the two syrk levels of step 1) is only for the
        robust scaling. SPLIT_IN and SPLIT_OUT come from ``split_flags`` for the
        polynomial and update levels (the polynomial level has no SPLIT_OUT), and the
        prologue has SPLIT_OUT if the plan has a residual step. The other levels get
        False, thus they have one variant for each value of the residual steps.
        """
        first_step = self.robust and level in (FIRST_GEMM_LEVEL, FIRST_GEMM_LEVEL + 1)
        options: dict[str, object] = {}
        if first_step and self.num_slots:
            options["maxnreg"] = _FIRST_STEP_TMA_REGISTERS
        gemm = phase >= PHASE_GRAM
        split_in, split_out = False, False
        if phase == PHASE_PROLOGUE:
            split_out = self.residual_steps > 0
        elif phase in (PHASE_POLYNOMIAL, PHASE_UPDATE):
            step = (level - FIRST_GEMM_LEVEL) // 3
            split_in, split_out = split_flags(step, self.steps, self.residual_steps)
            split_out = split_out and phase == PHASE_UPDATE
        return dict(
            NUM_GROUPS=len(self.groups),
            NUM_SLOTS=self.num_slots,
            HAS_PTR=any(group.gemm_class == CLASS_PTR for group in self.groups),
            STEPS=self.steps,
            PHASE=phase,
            LAST=level == self.levels - 1,
            FIRST_STEP=first_step,
            HINTS=self.hints,
            G_HINT=self._g_hint,
            QUEUE_CHUNK=queue_chunk,
            WIDTH=self.width,
            PRO_TILE=_PRO_TILE,
            PTR_TILES=_PTR_TILES,
            TMA_TILES=_TMA_TILES,
            ROBUST=self.robust,
            SPLIT_IN=split_in,
            SPLIT_OUT=split_out,
            num_warps=_GEMM_WARPS if gemm else _STREAMING_WARPS,
            num_stages=_NUM_STAGES,
            enable_fp_fusion=False,
            **options,
        )

    def _args(
        self,
        level: int,
        num_tasks: int,
        base: torch.Tensor,
        arena: torch.Tensor,
        arena8: torch.Tensor,
        out_arena: torch.Tensor,
        descriptors: tuple,
    ) -> tuple:
        """Give the runtime arguments of one level launch."""
        return (
            self.group_table,
            self.input_table,
            self.level_table,
            self.segment_table,
            self.coef,
            self.schedule_table,
            self.s4,
            self.part_max,
            self.part_sum,
            self.queue,
            arena,
            arena8,
            out_arena,
            base,
            descriptors,
            FP32_MARGIN,
            FP32_EPS,
            level,
            num_tasks,
        )

    def _tile_loop(self, phase: int) -> bool:
        """Give True if the level loops over its tasks on a ``stream_grid`` grid."""
        if not self.full:
            return True
        if phase in (PHASE_NORM, PHASE_SCHEDULE, PHASE_PROLOGUE):
            return _STREAMING_TILE_LOOP
        if self.num_slots:
            return _TMA_GEMM_TILE_LOOP
        return _PTR_GEMM_TILE_LOOP

    def _launch_list(
        self,
        base: torch.Tensor,
        arena: torch.Tensor,
        arena8: torch.Tensor,
        out_arena: torch.Tensor,
        descriptors: tuple,
    ) -> list[_Launch]:
        """Give the launches of one call, cached by the variant parts that a call sets.

        The first call for a key compiles the variant of each level. The key holds
        each property of the arguments that Triton specializes (the alignment of the
        base input, the input hint), and the other arguments keep their properties:
        the plan tensors and the arenas come from the caching allocator, and the
        counts are not specialized. Thus a call launches the cached variant directly,
        with no argument binding. O(levels).
        """
        aligned = base.data_ptr() % 16 == 0
        key = (self._g_hint, aligned)
        launches = self._launches.get(key)
        if launches is not None:
            return launches
        reason = (
            f"the call needs a new compiled variant (input hint {self._g_hint}, "
            f"aligned {aligned}). Give inputs with the 16-byte alignment of the "
            "warmup"
        )
        if self.frozen:
            raise ValueError(f"the plan is frozen after its warmup, but {reason}")
        _refuse_in_capture(reason)
        launches = []
        for level in range(self.levels):
            num_tasks = self._level_first[level + 1] - self._level_first[level]
            if level < FIRST_GEMM_LEVEL:
                phase = level
            else:
                phase = PHASE_GRAM + (level - FIRST_GEMM_LEVEL) % 3
            tile_loop = self._tile_loop(phase)
            streaming = phase in _STREAMING_PHASES and tile_loop
            chunk = _QUEUE_CHUNK if streaming else 0
            meta = self._meta(phase, level, chunk)
            grid, compiled, constexprs = num_tasks, None, ()
            if num_tasks:
                args = self._args(
                    level, num_tasks, base, arena, arena8, out_arena, descriptors
                )
                compiled = ns16_level_kernel.warmup(*args, grid=(1,), **meta)
                names = ns16_level_kernel.arg_names[len(args) :]
                constexprs = tuple(meta[name] for name in names)
                if tile_loop:
                    occupancy = kernel_occupancy(ns16_level_kernel, args, meta)
                    units = triton.cdiv(num_tasks, chunk) if chunk else num_tasks
                    grid = stream_grid(units, self.sm_budget, occupancy)
            launches.append(
                _Launch(level, phase, num_tasks, grid, compiled, constexprs)
            )
        self._launches[key] = launches
        return launches

    def run(
        self,
        inputs: Sequence[torch.Tensor],
        arena: torch.Tensor,
        arena8: torch.Tensor,
        out_arena: torch.Tensor,
        descriptors: _Descriptors,
    ) -> None:
        """Orthogonalize each group into ``out_arena``: one launch for each level.

        ``descriptors`` holds the descriptors of the arenas (:meth:`descriptors`). A
        GEMM level has one more launch for the tasks of the WS class, before the
        Triton launch. No host synchronization. O(steps·Σ batch·m²·n) device work.
        """
        tma = descriptors.tma
        # Triton launches and compiles on the current device.
        with torch.cuda.device(self.device):
            base = self._set_inputs(inputs)
            launches = self._launch_list(base, arena, arena8, out_arena, tma)
            with partition_scope(self.scope_budget, self.device, self.partition):
                self._copy_inputs(inputs)
                for launch in launches:
                    self._run_level(launch, base, arena, arena8, out_arena, descriptors)

    def _run_level(
        self,
        launch: _Launch,
        base: torch.Tensor,
        arena: torch.Tensor,
        arena8: torch.Tensor,
        out_arena: torch.Tensor,
        descriptors: _Descriptors,
    ) -> None:
        """Launch one level on the current stream: the WS tasks, then the Triton tasks.

        O(1) launches.
        """
        if self.ws is not None and launch.phase >= PHASE_GRAM:
            step = (launch.level - FIRST_GEMM_LEVEL) // 3
            self.ws.launch_fp16(
                launch.phase,
                step,
                launch.level == self.levels - 1,
                descriptors.ws,
                descriptors.ws_tables,
            )
        if not launch.num_tasks:
            return
        args = self._args(
            launch.level,
            launch.num_tasks,
            base,
            arena,
            arena8,
            out_arena,
            descriptors.tma,
        )
        launcher = launch.compiled[(launch.grid, 1, 1)]
        launcher(*args, *launch.constexprs)

    def allocate(self) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Give new fp16, fp8 and output arenas of the plan."""
        device = self.device
        arena = torch.empty(self.arena_size, dtype=torch.float16, device=device)
        arena8 = torch.empty(self.arena8_size, dtype=torch.float8_e4m3fn, device=device)
        out_arena = torch.empty(self.out_size, dtype=self.out_dtype, device=device)
        return arena, arena8, out_arena


# ── Public API ──────────────────────────────────────────────────────────────


class GroupedNewtonSchulzFp16:
    """The fp16 Newton-Schulz iteration of the shape groups of one wave.

    Build one plan for each wave of an optimizer step. A call takes one input stack
    for each group, and launches one kernel for each level over all the groups:
    3 + 3·steps launches. With WS groups, a GEMM level that also has Triton tasks
    has one more launch.

    The outputs are fp32 by default, the exact value of the result: X̂·2^-kx of the
    last step (default scaling) or (X̂ + 2^-6·R̂)·2^-kx (robust scaling).
    ``out_dtype`` fp16 or bf16 gives that value rounded to nearest.

    The workspace is the fp16 arena (X̂, Â and B̂), the fp8 e4m3 arena (R̂ᵀ and B̂₈ of
    the robust scaling, a small placeholder for the default scaling) and the output
    arena. They have the elements of ``workspace_numels`` and ``workspace_bytes`` in
    total:

    - ``workspace="plan"`` (the preset value): the plan allocates the workspace one
      time and keeps it. The outputs are views of its output arena, thus a call
      writes over the outputs of the call before it.
    - ``workspace="caller"``: each call gets an :class:`NSWorkspace`
      (:meth:`new_workspace`), and the outputs are views of its output arena. The
      outputs are correct only while the caller keeps the workspace and gives it to
      no other call.

    With ``workspace="caller"``, the plan keeps the TMA descriptors and the WS tables
    for the three addresses of the last workspace. They refer to borrowed views of
    the arenas (``_launch.borrow``), thus the plan keeps no reference to a buffer of
    the caller. A new address makes new descriptors, O(slots) host work. For the
    same addresses, the plan only compares them. A CUDA graph of a call holds the
    addresses of its workspace: keep that workspace for each replay.

    The plan also keeps ``device_bytes`` of tables, scratch and counters. Two plans
    of one step have their own counters, thus they can run one after the other on
    one stream. Two such plans can also share one caller workspace: the second call
    then writes over the outputs of the first. Do not call one plan on two streams
    at the same time: the plan holds counters in device memory.
    """

    def __init__(
        self,
        specs: Sequence[NSGroupSpec],
        *,
        g_dtype: torch.dtype = torch.float32,
        out_dtype: torch.dtype = torch.float32,
        scaling: str = "default",
        sm_budget: int | None = None,
        device: torch.device | str | int = "cuda",
        gemm: str = "auto",
        workspace: str = "plan",
        partition: bool = True,
        residual_steps: int | None = None,
        schedule: Schedule | None = None,
    ) -> None:
        """Assign the classes, carve the buffers and build the tables.

        Args:
            specs: The shape groups, in the order of the inputs of a call. The
                ``split`` field of a spec has no effect: a·X + B X has one rounding
            g_dtype: The dtype of each input stack (fp32, bf16 or fp16)
            out_dtype: The dtype of the outputs: fp32 (the exact result), fp16 or bf16
            scaling: "default" (the preset value): CLIENT_5 (the 5-step schedule of
                the default scaling) and the Frobenius norm.
                "robust": the scaling of the Mockingbird optimizer, the S4 norm and
                the fp8 split storage of X (the module docstring)
            sm_budget: The number of SMs that are free for the kernels. None gives
                the preset ``DEFAULT_SM_BUDGET`` (116)
            device: The CUDA device, sm_90 or a subsequent architecture
            gemm: The GEMM levels. "auto" (the preset value): "ws" if one group
                that the WS kernels accept has a GEMM work batch·m²·n of
                ``_ns_ws.AUTO_MIN_WORK_FP16`` or more (``_ns_ws.auto_uses_ws``), else
                "triton". "auto" also gives "triton" on a device or a Triton with no
                WS kernels. "triton": the Triton level kernel for each group. "ws":
                the Gluon kernels of ``_ns_ws`` (the "fp16" policy) for each group
                that they accept (sm_90 and Gluon necessary). The three give the
                same bits
            workspace: "plan" (the preset value): the plan keeps its workspace.
                "caller": each call gets an NSWorkspace
            partition: True (the preset value): each call launches on a partition
                stream of sm_budget SMs. False: each call launches on the stream of
                the caller with the grid of sm_budget. As for
                ``GroupedNewtonSchulz``
            residual_steps: The robust scaling only: the split storage is in the
                steps 1 to residual_steps, from 0 to the steps of the schedule
                (``_ns16_tiles.split_flags``). None (the preset value) gives 3 for
                CERT6_ROBUST and the split in each step for another schedule
                (``_ns16_tiles.preset_residual_steps``). With fewer residual steps
                than steps, the output is fp32(X̂)·2^-kx, and 0 has no fp8
                operation. The default scaling must give None
            schedule: The robust scaling only: the (a, b, c) of each step, 1 to 8
                steps. None (the preset value) gives CERT6_ROBUST. The certified
                schedules are in ``mockingbird.schedules`` (CERT6_ROBUST,
                CERT7_ROBUST, CERT8_ROBUST). The default scaling must give None

        Raises:
            ValueError: If a spec, a dtype, the scaling, the budget, the device, gemm,
                workspace, schedule or residual_steps is not valid, or if gemm is
                "ws" with no sm_90 device or no Gluon
            RuntimeError: If partition is True and no partition is possible

        No host synchronization. O(groups·levels) host work, and O(tasks of one
        step) for the records of the WS levels.
        """
        _check_specs(specs)
        _check_dtypes(g_dtype, out_dtype)
        _check_gemm(gemm)
        self.workspace = _check_workspace_choice(workspace)
        self.partition = bool(partition)
        self.scaling = _check_scaling(scaling)
        self.schedule = _check_schedule(self.scaling, schedule)
        self.residual_steps = _check_residual_option(
            self.scaling, residual_steps, self.schedule
        )
        device = _resolve_device(device)
        _check_device(device, specs)
        self.device = device
        self.specs = list(specs)
        self.g_dtype = g_dtype
        self.out_dtype = out_dtype
        self.gemm = gemm
        self._plan = _Fp16Plan(
            self.specs,
            g_dtype,
            out_dtype,
            scaling,
            resolve_sm_budget(sm_budget),
            device,
            gemm,
            self.partition,
            self.residual_steps,
            self.schedule,
        )
        # The SM count of the partition, or the budget on the stream of the caller.
        self.sm_budget = self._plan.sm_budget
        # The arenas, descriptors and outputs of workspace="plan", else None. A
        # caller workspace sets the descriptors and their arena addresses at a call.
        self.arena: torch.Tensor | None = None
        self.arena8: torch.Tensor | None = None
        self.out_arena: torch.Tensor | None = None
        self._descriptors: _Descriptors | None = None
        self._descriptor_key: tuple[int, int, int] | None = None
        self._outputs: list[torch.Tensor] | None = None
        if self.workspace == "plan":
            self.arena, self.arena8, self.out_arena = self._plan.allocate()
            self._descriptors = self._plan.descriptors(
                self.arena, self.arena8, self.out_arena
            )
            self._descriptor_key = (
                self.arena.data_ptr(),
                self.arena8.data_ptr(),
                self.out_arena.data_ptr(),
            )
            self._outputs = self._plan.outputs(self.out_arena)

    @property
    def workspace_numels(self) -> dict[str, int]:
        """Give the elements of each buffer of a workspace, by NSWorkspace field.

        "arena" is fp16, "arena8" is fp8 e4m3 and "out_arena" has the out_dtype of
        the plan. A buffer with the maximum of a field over some plans is
        sufficient for each of them.
        """
        plan = self._plan
        return {
            "arena": plan.arena_size,
            "out_arena": plan.out_size,
            "arena8": plan.arena8_size,
        }

    @property
    def workspace_bytes(self) -> int:
        """Give the device bytes of one workspace: the three arenas."""
        plan = self._plan
        out_size = self.out_dtype.itemsize
        return 2 * plan.arena_size + plan.arena8_size + out_size * plan.out_size

    @property
    def device_bytes(self) -> int:
        """Give the device bytes that the plan keeps for as long as it exists.

        The bytes of the tables, the scratch, the counters and the WS records, with
        the input table that the first call makes. With workspace="plan", the
        workspace (``workspace_bytes``) also. A group with a strided input adds one
        copy of its stack (batch·rows·cols values of g_dtype) at the first such
        call. The caching allocator can hold more: it rounds each tensor up to a
        multiple of 512 bytes, and it can give a tensor of 1 MiB or more a cached
        block that is larger by less than 1 MiB. O(groups).
        """
        workspace = self.workspace_bytes if self.workspace == "plan" else 0
        return self._plan.device_bytes() + workspace

    def new_workspace(self) -> NSWorkspace:
        """Give a new workspace of the plan: ``torch.empty`` buffers on its device."""
        arena, arena8, out_arena = self._plan.allocate()
        return NSWorkspace(arena=arena, out_arena=out_arena, arena8=arena8)

    @property
    def classes(self) -> dict[int, str]:
        """Give the GEMM class of each group: "ws", "tma" or "ptr"."""
        return {
            group.index: CLASS_NAMES[group.gemm_class] for group in self._plan.by_index
        }

    def warmup(self, *, freeze: bool = False) -> None:
        """Compile each level with contiguous inputs of zeros, and wait for the device.

        Call it before the first training step. It synchronizes the host. With
        workspace="caller", the call gets a temporary workspace. With ``freeze``, the
        plan then refuses a call that needs a new compiled variant (:meth:`freeze`).
        """
        inputs = []
        for spec in self.specs:
            if spec.two_d:
                shape: tuple[int, ...] = (spec.rows, spec.cols)
            else:
                shape = (spec.batch, spec.rows, spec.cols)
            inputs.append(torch.zeros(shape, dtype=self.g_dtype, device=self.device))
        workspace = self.new_workspace() if self.workspace == "caller" else None
        self(inputs, workspace=workspace)
        torch.cuda.synchronize(self.device)
        if freeze:
            self.freeze()

    def freeze(self) -> None:
        """Make each later call that needs a new compiled variant raise ValueError.

        A new variant compiles for some seconds inside the collectives of a training
        step, and the other ranks wait for it. O(1).
        """
        self._plan.frozen = True

    def _check_workspace(self, workspace: NSWorkspace) -> tuple[torch.Tensor, ...]:
        """Do a check of a caller workspace, and give its fp16, fp8 and output arenas.

        Raises:
            ValueError: If a buffer does not agree with the plan
                (``_check_workspace_buffers``)
        """
        plan = self._plan
        return tuple(
            _check_workspace_buffers(
                [
                    ("arena", workspace.arena, plan.arena_size, torch.float16),
                    (
                        "arena8",
                        workspace.arena8,
                        plan.arena8_size,
                        torch.float8_e4m3fn,
                    ),
                    ("out_arena", workspace.out_arena, plan.out_size, self.out_dtype),
                ],
                self.device,
            )
        )

    def _descriptors_of(
        self, arena: torch.Tensor, arena8: torch.Tensor, out_arena: torch.Tensor
    ) -> _Descriptors:
        """Give the descriptors and WS tables of three arenas, and keep them.

        Arenas at the addresses of the last arenas get the descriptors of the last
        arenas. New addresses get descriptors of borrowed views of the arenas
        (``_launch.borrow``). O(1) host work for the same addresses, O(slots) else.
        """
        key = (arena.data_ptr(), arena8.data_ptr(), out_arena.data_ptr())
        if key != self._descriptor_key:
            plan = self._plan
            self._descriptors = plan.descriptors(
                borrow(arena[: plan.arena_size]),
                borrow(arena8[: plan.arena8_size]),
                borrow(out_arena[: plan.out_size]),
            )
            self._descriptor_key = key
        return self._descriptors

    def _check_inputs(self, inputs: Sequence[torch.Tensor]) -> None:
        """Do a check of the inputs of a call against the specs.

        Raises:
            ValueError: If the count, a shape, a dtype or the device of an input does
                not match
        """
        if len(inputs) != len(self.specs):
            raise ValueError(
                f"the plan has {len(self.specs)} shape groups, got {len(inputs)} "
                "inputs. Give one input for each group, in the order of the specs"
            )
        for spec, tensor in zip(self.specs, inputs, strict=True):
            if not isinstance(tensor, torch.Tensor):
                raise ValueError(
                    f"each input must be a torch.Tensor, got {type(tensor).__name__}"
                )
            if spec.two_d:
                expected: tuple[int, ...] = (spec.rows, spec.cols)
            else:
                expected = (spec.batch, spec.rows, spec.cols)
            if (
                tuple(tensor.shape) != expected
                or tensor.dtype != self.g_dtype
                or tensor.device != self.device
            ):
                raise ValueError(
                    f"an input of shape {tuple(tensor.shape)}, {tensor.dtype} on "
                    f"{tensor.device} does not match {spec} ({self.g_dtype} on "
                    f"{self.device}). Give the input of the spec"
                )

    def __call__(
        self,
        inputs: Sequence[torch.Tensor],
        *,
        workspace: NSWorkspace | None = None,
    ) -> list[torch.Tensor]:
        """Orthogonalize each group, and give the outputs in the layout of the inputs.

        Args:
            inputs: One stack for each spec, in spec order
            workspace: The buffers of the call for a plan with workspace="caller".
                None for a plan with workspace="plan"

        Returns:
            The output of each group (``out_dtype``), as views of the output arena
            of the plan or of ``workspace.out_arena``

        Raises:
            ValueError: If the inputs do not match the specs, if the workspace does
                not agree with the workspace mode of the plan, or if a buffer of the
                workspace is not valid

        No host synchronization. O(steps·Σ batch·m²·n) device work. A caller
        workspace adds O(groups) host work for the output views.
        """
        caller = _check_call_workspace(self.workspace, workspace)
        self._check_inputs(inputs)
        if caller is None:
            arena, arena8, out_arena = self.arena, self.arena8, self.out_arena
            outputs = self._outputs
        else:
            arena, arena8, out_arena = self._check_workspace(caller)
            outputs = self._plan.outputs(out_arena)
        descriptors = self._descriptors_of(arena, arena8, out_arena)
        self._plan.run(inputs, arena, arena8, out_arena, descriptors)
        return list(outputs)


# The most plans in the cache of :func:`orthogonalize_fp16`. A new plan over the
# limit removes the plan that a call used last the longest time ago.
MAX_SINGLE_PLANS = 64
# (rows, cols, batch, dtype, 2-D, device index, budget, scaling, out dtype,
# partition, gemm, residual steps, schedule) -> the plan of one group, in the sequence
# of the last use.
_SINGLE_PLANS: OrderedDict[tuple, _Fp16Plan] = OrderedDict()
# True after freeze_plans(): a new key of the cache raises.
_FROZEN_CACHE = False


def freeze_plans(frozen: bool = True) -> None:
    """Set the freeze of the plan cache of :func:`orthogonalize_fp16`.

    With ``frozen``, a call whose plan is not in the cache raises ValueError, and
    each cached plan refuses a new compiled variant. O(plans).
    """
    global _FROZEN_CACHE
    _FROZEN_CACHE = bool(frozen)
    for plan in _SINGLE_PLANS.values():
        plan.frozen = _FROZEN_CACHE


def _single_plan(
    G: torch.Tensor,
    scaling: str,
    out_dtype: torch.dtype,
    sm_budget: int,
    partition: bool = True,
    gemm: str = "auto",
    residual_steps: int | None = None,
    schedule: Schedule | None = None,
) -> _Fp16Plan:
    """Give the cached plan of the shape group of G.

    ``residual_steps`` and ``schedule`` are checked values
    (:func:`_check_residual_option`, :func:`_check_schedule`).

    Raises:
        ValueError: If the key is new and :func:`freeze_plans` froze the cache
    """
    two_d = G.ndim == 2
    batch = 1 if two_d else G.shape[0]
    rows, cols = G.shape[-2:]
    key = (rows, cols, batch, G.dtype, two_d, G.device.index, sm_budget, scaling)
    key += (out_dtype, partition, gemm, residual_steps, schedule)
    plan = _SINGLE_PLANS.get(key)
    if plan is not None:
        _SINGLE_PLANS.move_to_end(key)
        return plan
    if _FROZEN_CACHE:
        raise ValueError(
            "the plan cache of orthogonalize_fp16 is frozen, but the call needs a new "
            f"plan for the key {key}. Call orthogonalize_fp16 with this shape before "
            "the freeze"
        )
    spec = NSGroupSpec(rows, cols, batch, two_d=two_d)
    plan = _Fp16Plan(
        [spec],
        G.dtype,
        out_dtype,
        scaling,
        sm_budget,
        G.device,
        gemm,
        partition,
        residual_steps,
        schedule,
    )
    _SINGLE_PLANS[key] = plan
    while len(_SINGLE_PLANS) > MAX_SINGLE_PLANS:
        _SINGLE_PLANS.popitem(last=False)
    return plan


def orthogonalize_fp16(
    G: torch.Tensor,
    *,
    scaling: str = "default",
    out_dtype: torch.dtype = torch.float32,
    sm_budget: int | None = None,
    partition: bool = True,
    gemm: str = "auto",
    residual_steps: int | None = None,
    schedule: Schedule | None = None,
) -> torch.Tensor:
    """Orthogonalize one matrix or one stack with the fp16 iteration.

    The first call for a shape group builds its plan and compiles its levels. The
    plan is in a cache. Each call allocates its buffers and its output from the
    caching allocator, and it does not synchronize the host.

    All the calls of one shape group share the plan in the cache, and a call writes
    the device tables of that plan. Thus a CUDA graph that captures this function
    reads the tables of the last call before each replay. For a graph, build a
    :class:`GroupedNewtonSchulzFp16` and keep it for the graph only.

    Args:
        G: (rows, cols) or (batch, rows, cols), fp32, bf16 or fp16, CUDA, any strides
        scaling: "default" (the preset value) or "robust", as for
            :class:`GroupedNewtonSchulzFp16`
        out_dtype: fp32 (the preset, the exact result), fp16 or bf16
        sm_budget: The number of SMs that are free for the kernels. None gives the
            preset ``DEFAULT_SM_BUDGET`` (116)
        partition: True (the preset) launches on a partition stream of sm_budget SMs,
            False on the stream of the caller (``GroupedNewtonSchulzFp16``)
        gemm: "auto" (the preset), "triton" or "ws", as for
            :class:`GroupedNewtonSchulzFp16`
        residual_steps: The robust scaling only: None (the preset of the schedule)
            or 0 to the steps, as for :class:`GroupedNewtonSchulzFp16`
        schedule: The robust scaling only: None (CERT6_ROBUST) or 1 to 8 steps
            (a, b, c), as for :class:`GroupedNewtonSchulzFp16`

    Returns:
        The result with the shape of G, in ``out_dtype``. For rows > cols it is the
        transposed view of a contiguous tensor

    Raises:
        ValueError: If G is not a valid CUDA input, if the device is older than
            sm_90, if the scaling, out_dtype, sm_budget, gemm, schedule or
            residual_steps is not valid, if gemm is "ws" with no sm_90 device or no
            Gluon, or if the plan cache is frozen and the plan is new. In a CUDA graph
            capture, the buffers of a call come from the pool of the graph

    O(steps·batch·m²·n) device work, with m = min(rows, cols).
    """
    _check_input(G)
    scaling = _check_scaling(scaling)
    _check_gemm(gemm)
    checked_schedule = _check_schedule(scaling, schedule)
    residual_steps = _check_residual_option(scaling, residual_steps, checked_schedule)
    _check_dtypes(G.dtype, out_dtype)
    rows, cols = G.shape[-2:]
    batch = 1 if G.ndim == 2 else G.shape[0]
    _check_device(G.device, [NSGroupSpec(rows, cols, batch)])
    budget = resolve_sm_budget(sm_budget)
    plan = _single_plan(
        G,
        scaling,
        out_dtype,
        budget,
        bool(partition),
        gemm,
        residual_steps,
        checked_schedule,
    )
    arena, arena8, out_arena = plan.allocate()
    descriptors = plan.descriptors(arena, arena8, out_arena)
    plan.run([G], arena, arena8, out_arena, descriptors)
    return plan.outputs(out_arena)[0]
