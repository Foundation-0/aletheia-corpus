"""FP64 Householder-Delta verification. Called by test_stage3_kernels_cpu.py."""

from __future__ import annotations

from functools import partial
import importlib.util
from pathlib import Path
import sys
from types import FunctionType, SimpleNamespace

import torch

import fused_householder_delta as hd
from fused_householder_delta import (
    fused_householder_delta,
    householder_delta_adjoint_fp64 as adjoint,
    householder_delta_chunk_vectorized as wy,
    householder_delta_ref_fp64 as recurrent,
)

_DTYPE = torch.float64
_TOL = 1e-12
_GRADS = ("dquery", "dkey", "dvalue", "dg", "dbeta", "dinitial")


def _compare(label, actual, expected):
    if (actual.shape != expected.shape or actual.dtype != _DTYPE
            or expected.dtype != _DTYPE or actual.device.type != "cpu"):
        raise RuntimeError(f"{label} tensor mismatch {actual.shape} {expected.shape} {actual.dtype}")
    error = (actual.detach() - expected.detach()).abs().max().item() if actual.numel() else 0.0
    if not error <= _TOL:  # Reject NaNs too, even with python -O.
        raise ArithmeticError(f"{label} max_abs_err={error} exceeds {_TOL}")
    return error


def _stage2_step():
    # Load the actual Stage-2 single-step API without using its chunk implementation.
    path = Path(__file__).resolve().parents[1] / "stage2_fcnet_v2" / "architecture_v2.py"
    spec = importlib.util.spec_from_file_location("_stage3_stage2_oracle", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module  # Required by dataclasses with postponed annotations.
    spec.loader.exec_module(module)
    return module.step_gated_delta_rule


def _fixture(seed, b, t, hk, hv, dk, dv, variant=""):
    gen = torch.Generator(device="cpu").manual_seed(seed)

    def rand(*shape):
        return torch.randn(*shape, dtype=_DTYPE, generator=gen)

    # Match the strided slices of the combined Stage-2 QKV linear projection.
    q, k, v = rand(b, t, 2 * hk * dk + hv * dv).split((hk * dk, hk * dk, hv * dv), dim=2)
    q, k = q.reshape(b, t, hk, dk), k.reshape(b, t, hk, dk)
    v = v.reshape(b, t, hv, dv)
    g = -torch.nn.functional.softplus(rand(b, t, hv) - 2.5)
    beta = 2 * rand(b, t, hv).sigmoid()
    if variant == "reflect":
        k = k[:, :1].expand_as(k)
        g.zero_()
        beta.fill_(2 - 2**-25)
    if variant == "extreme":
        g[:, ::4] = -1000
        beta[:, ::2], beta[:, 1::2] = 2**-30, 2 - 2**-30
    if variant == "zero":
        q, k = torch.zeros_like(q), torch.zeros_like(k)
    inputs = (q, k, v, g, beta, rand(b, hv, dk, dv))
    cotangents = (rand(b, t, hv, dv), rand(b, hv, dk, dv))
    return inputs, cotangents


def _forward(fn, inputs):
    return fn(*inputs[:5], initial_state=inputs[5], output_final_state=True)


def _vjp(fn, inputs, upstream):
    leaves = tuple(x.detach().requires_grad_(True) for x in inputs)
    outputs = _forward(fn, leaves)
    gradients = torch.autograd.grad(outputs, leaves, grad_outputs=upstream)
    return tuple(x.detach() for x in outputs), gradients


def _finite_difference(full):
    # Eight-point central derivative at h=2^-7. The tiny problem uses the full
    # coordinate basis. The longer case crosses a chunk with one direction per
    # input family. Batch the perturbations as independent sequences.
    xs, cot = _fixture(918, 1, 2 if full else 35, 1, 1, 3, 2)
    gen = torch.Generator(device="cpu").manual_seed(129)
    sizes = [x.numel() for x in xs]
    n = sum(sizes) if full else len(xs)
    directions = []
    for i, x in enumerate(xs):
        d = x.new_zeros((n, *x.shape[1:]))
        if full:
            offset = sum(sizes[:i])
            d[offset:offset + sizes[i]] = torch.eye(sizes[i], dtype=_DTYPE).reshape(-1, *x.shape[1:])
        else:
            vector = torch.randn(x.shape[1:], generator=gen, dtype=_DTYPE)
            d[i] = vector / vector.norm()
        directions.append(d)
    h = 2.0**-7
    offsets = torch.tensor([1, 2, 3, 4, -1, -2, -3, -4], dtype=_DTYPE)
    weights = torch.tensor([4/5, -1/5, 4/105, -1/280], dtype=_DTYPE)
    probes = [
        (x + (h * offsets).view(1, 8, *([1] * (x.ndim - 1))) * d.unsqueeze(1)).flatten(0, 1)
        for x, d in zip(xs, directions, strict=True)
    ]
    manual = adjoint(*xs, *cot)
    expected = sum((d * grad).flatten(1).sum(1) for d, grad in zip(directions, manual, strict=True))
    peak = 0.0
    for fn in (recurrent, wy):
        derivatives = []
        for result, seed in zip(_forward(fn, probes), cot, strict=True):
            plus, minus = result.reshape(n, 8, -1).chunk(2, dim=1)
            # Subtract the paired outputs before contracting the cotangent.
            derivatives.append((((plus - minus) @ seed.flatten()) @ weights) / h)
        peak = max(peak, _compare(f"finite difference {fn.__name__}", sum(derivatives), expected))
    return n, peak


class _Pointer:
    """Minimal masked pointer semantics for the HD JIT source, in elements."""

    def __init__(self, x, offset=0):
        self.x, self.offset = x, offset

    def __add__(self, offset):
        return _Pointer(self.x, self.offset + offset)

    def _access(self, mask):
        offset = self.offset if mask is None else self.offset[mask.expand_as(self.offset)]
        if (offset < 0).any():
            raise IndexError("negative HD offset")
        # Preserve projection strides and storage offsets for noncontiguous QKV.
        n = self.x.untyped_storage().nbytes() // self.x.element_size() - self.x.storage_offset()
        return self.x.as_strided((n,), (1,)), offset

    def load(self, mask=None, other=0.0):
        data, index = self._access(mask)
        if mask is None:
            return data[index]
        return data.new_full(self.offset.shape, other).masked_scatter_(mask, data[index])

    def store(self, values, mask=None):
        data, index = self._access(mask)
        if not data[index].isnan().all() or index.unique().numel() != index.numel():
            raise RuntimeError("overlapping HD stores")
        data[index] = values if mask is None else values[mask.expand_as(values)]


def _jit_formulas_fp64(xs, cot, *, has_initial=True, has_dy=True, has_dsn=True):
    """Run the very same JIT Python bodies over CPU FP64 PyTorch primitives.

    Only algebra, masks and addresses are modeled. GPU lowering, rounding,
    layout, and scheduling require separate tests. The oracle is recurrent.
    """
    tl = SimpleNamespace(
        float32=torch.float64, load=_Pointer.load, store=_Pointer.store,
        program_id=lambda axis: tl.pid, arange=torch.arange, static_range=range,
        range=lambda a, b, **kw: range(a, b), cdiv=lambda t, c: (t + c - 1) // c,
        sum=torch.sum, where=torch.where, rsqrt=torch.rsqrt,
        cumsum=lambda x, axis, reverse=False: (x.flip(axis).cumsum(axis).flip(axis)
                                              if reverse else x.cumsum(axis)),
        exp=torch.exp, trans=torch.t, full=lambda shape, x, dtype: torch.full(shape, x, dtype=dtype),
        dot=lambda lhs, rhs, input_precision: lhs @ rhs,
    )
    # Bind only the listed JIT functions and CPU adapter. Never patch Triton globals.
    namespace = {"tl": tl}
    for name in ("_mm", "_inverse32", "_wy", "_hd_forward", "_hd_backward"):
        namespace[name] = FunctionType(getattr(hd, name).fn.__code__, namespace)
    q, k, v = map(hd._packed_or_view, xs[:3])
    g, beta, initial = xs[3:]
    b, t, h, dk = q.shape
    dv = v.size(-1)
    config = (t, h, dk, dv, q.stride(1), k.stride(1), v.stride(1))
    tape = q.new_full((b, h, (t + 31) // 32, dk, dv), torch.nan)
    outputs = tuple(x.new_full(x.shape, torch.nan) for x in cot)
    grads = tuple(x.new_full(x.shape, torch.nan) for x in xs)
    args = tuple(map(_Pointer, (q, k, v, g, beta)))
    fwd = (*args, _Pointer(initial) if has_initial else None, _Pointer(outputs[0]),
           _Pointer(tape), _Pointer(outputs[1]) if has_dsn else None)
    bwd = (*args, _Pointer(tape), _Pointer(cot[0]) if has_dy else None,
           _Pointer(cot[1]) if has_dsn else None,
           *map(_Pointer, grads[:5]), _Pointer(grads[5]) if has_initial else None)
    for pid in range(b * h):
        tl.pid = pid
        namespace["_hd_forward"](*fwd, *config, has_initial, True, has_dsn)
        namespace["_hd_backward"](*bwd, *config, has_dy, has_dsn, has_initial)
    return (outputs[0], outputs[1] if has_dsn else None, *grads[:5], grads[5] if has_initial else None)


def _causality(inputs):
    # Cut inside the second chunk, with a nontrivial incoming state.
    cut = 43
    leaves = tuple(x.detach().requires_grad_(True) for x in inputs)
    y, omitted = fused_householder_delta(*leaves[:5], initial_state=leaves[-1])
    if omitted is not None:
        raise RuntimeError("unexpected final state with output_final_state=False")
    dy = torch.autograd.grad(y[:, :cut].square().sum(), leaves[:5])
    if any(torch.count_nonzero(d[:, cut:]).item() for d in dy):
        raise ArithmeticError("nonzero future gradient")
    prefix, state = wy(*(x[:, :cut] for x in inputs[:5]), initial_state=inputs[5], output_final_state=True)
    suffix, _ = wy(*(x[:, cut:] for x in inputs[:5]), initial_state=state)
    return _compare("split sequence", torch.cat((prefix, suffix), dim=1), y)


def run_hd_checks():
    step = _stage2_step()
    cases = [
        (1, 1, 1, 1, 3, 2, ""),
        (2, 31, 2, 2, 7, 5, "extreme"),
        (1, 32, 1, 1, 16, 16, "zero"),
        (2, 33, 2, 4, 8, 6, ""),
        (1, 65, 1, 1, 16, 16, "reflect"),
        (2, 97, 2, 2, 8, 8, ""),
        (16, 256, 4, 4, 16, 16, ""),
        (2, 33, 2, 2, 16, 16, "extreme"),
    ]
    peaks = {}

    def check(label, actual, expected):
        peaks[label] = max(peaks.get(label, 0.0), _compare(label, actual, expected))

    for i, dims in enumerate(cases):
        xs, cot = _fixture(370 + i, *dims)
        # Unit cotangents make the absolute gradient tolerance well-defined
        # even when the Jacobian at q=k=0 scales with 1/sqrt(eps).
        cot = tuple(x / x.norm() for x in cot)
        expected, gradients = _vjp(recurrent, xs, cot)
        state = xs[5]
        outputs = []
        for token in zip(*(x.unbind(1) for x in xs[:5]), strict=True):
            y, state = step(*token, state=state)
            outputs.append(y)
        check("stage2_step", torch.stack(outputs, dim=1), expected[0])
        check("stage2_step", state, expected[1])
        result, grads = _vjp(wy, xs, cot)
        check("wy_output", result[0], expected[0])
        check("wy_final", result[1], expected[1])
        for name, grad, want in zip(_GRADS, grads, gradients, strict=True):
            check("wy_" + name, grad, want)
        manual = adjoint(*xs, *cot)
        for name, grad, want, chunked in zip(_GRADS, manual, gradients, grads, strict=True):
            check("adjoint_" + name, grad, want)
            check("adjoint_vs_wy", grad, chunked)
        if dims[4:6] == (16, 16):
            simulated = _jit_formulas_fp64(xs, cot)
            for name, actual, want in zip(("y", "state", *_GRADS), simulated, expected + gradients, strict=True):
                check("jit_formula_" + name, actual, want)
            for actual, chunked in zip(simulated, result + grads, strict=True):
                check("jit_vs_wy", actual, chunked)
            for actual, analytical in zip(simulated[2:], manual, strict=True):
                check("jit_vs_adjoint", actual, analytical)
        if dims[1] == 97:
            peaks["causal_split"] = _causality(xs)
            for fn_chk in (fused_householder_delta, wy):
                try:
                    fn_chk(*xs[:5], chunk_size=64, initial_state=xs[5])
                except ValueError:
                    pass
                else:
                    raise RuntimeError(f"{fn_chk.__name__} admitted forbidden chunk_size=64")
            peaks["c64_rejected"] = 0.0
        if dims[2] != dims[3]:
            compiled = torch.compile(wy, backend="aot_eager", fullgraph=True)
            compiled_result, compiled_grad = _vjp(compiled, xs, cot)
            for actual, want in zip(compiled_result + compiled_grad, expected + gradients, strict=True):
                check("compiled_aot_eager", actual, want)

    # Check ordinary training without a state and the state-only loss branch.
    xs, cot = _fixture(219, 2, 47, 2, 2, 16, 16)
    for state_loss in (False, True):
        probe = xs if state_loss else (*xs[:5], torch.zeros_like(xs[5]))
        seeds = (torch.zeros_like(cot[0]), cot[1]) if state_loss else (cot[0], torch.zeros_like(cot[1]))
        expected, gradients = _vjp(recurrent, probe, seeds)
        result = _jit_formulas_fp64(xs, cot, has_initial=state_loss, has_dy=not state_loss, has_dsn=state_loss)
        for actual, want in zip(result, expected + gradients, strict=True):
            if actual is not None:
                check("jit_optional", actual, want)

    xs, _ = _fixture(917, 1, 0, 1, 1, 4, 6)
    for fn in (recurrent, wy, fused_householder_delta):
        empty, state = _forward(fn, xs)
        check("empty", empty, xs[2])
        check("empty", state, xs[5])
        if fn(*xs[:5], output_final_state=True)[1] is not None:
            raise RuntimeError("Stage-2 empty sequence convention requires no implicit final state")

    xs, _ = _fixture(917, 1, 34, 1, 1, 4, 6)
    expected = _forward(recurrent, (*xs[:5], torch.zeros_like(xs[5])))
    for result, want in zip(fused_householder_delta(*xs[:5], output_final_state=True), expected, strict=True):
        check("implicit_initial", result, want)
    # Exercise the public Inductor entry point, including compiled backward.
    xs, cot = _fixture(38, 1, 39, 1, 1, 16, 16)
    expected, gradients = _vjp(recurrent, xs, cot)
    actual, grads = _vjp(hd.compiled_householder_delta, xs, cot)
    for got, want in zip(actual + grads, expected + gradients, strict=True):
        check("compiled_inductor", got, want)
    n1, peaks["fd_coordinate"] = _finite_difference(True)
    n2, peaks["fd_directional"] = _finite_difference(False)
    return {"parity_cases": len(cases), "fd_probes": n1 + n2, "max_abs_err": peaks}
