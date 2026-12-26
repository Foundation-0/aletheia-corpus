"""Ampere unpack for the two on-disk expert formats. No weight caching here."""
import triton
import triton.language as tl


@triton.jit
def unpack(Raw, Scale, Factor, F4, F8, Out, NV: tl.constexpr, GU: tl.constexpr,
           BLOCK: tl.constexpr):
    i = tl.program_id(0) * BLOCK + tl.arange(0, BLOCK)
    if NV:
        b = tl.load(Raw + i // 2).to(tl.int32)
        idx = (b >> ((i % 2) * 4)) & 15
        s = tl.load(Scale + i // 16).to(tl.int32)
        a = tl.div_rn(tl.load(Factor), tl.load(Factor + 1))
        w = (tl.load(F4 + idx) * tl.load(F8 + s)) * a
    else:
        s = tl.load(Scale + i // 32).to(tl.float32)
        w = tl.load(F8 + tl.load(Raw + i).to(tl.int32)) * tl.exp2(s - 127.)
    if GU:
        row = i // 2304
        i = (row // 2 + (row % 2) * 1152) * 2304 + i % 2304
    tl.store(Out + i, w)
