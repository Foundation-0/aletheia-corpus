"""Packed CUDA ledger ABI and bounded batches."""

import ctypes as C
from engine55 import *

lib = C.CDLL(str(Path("build/ledger48.so").resolve()))
lib.apply_events.argtypes = [C.c_void_p] * 3 + [C.c_int] * 3 + [C.c_void_p]
lib.apply_events.restype = None


def ptrs(*tensors):
    check(all(x.is_contiguous() and x.is_cuda for x in tensors), "device layout")
    return [x.data_ptr() for x in tensors]


def scan(state, events, mode=2):
    b, n, width = events.shape
    check(
        width == 5
        and state.shape == (b, 640)
        and state.dtype == torch.uint8
        and events.dtype == torch.int64
        and mode in range(3),
        "ledger",
    )
    out = torch.empty(b, n, 2, device="cuda", dtype=torch.int64)
    lib.apply_events(*ptrs(state, events, out), b, n, mode, torch.cuda.current_stream().cuda_stream)
    return out


def empty(b):
    return torch.zeros(b, 640, device="cuda", dtype=torch.uint8)


from routing55 import *
from fixtures48 import *


def chosen(m, seed, diagnostic=False):
    key = m + str(seed)
    lock = obj("LOCK.json")
    arm = lock["arm"]
    state = torch.load("raw/" + key + ".pt", map_location="cpu", weights_only=True)
    d = state["mix"]["mean"].size(-1)

    def load_head(cls, k):
        net = cls(d)
        net.load_state_dict(state[k])
        return net.eval().requires_grad_(False).cuda()

    return dict(
        ptr=load_head(Pointer, "ptr") if m == "instruct" else None,
        mix=load_head(Gate, "mix") if diagnostic or arm in (CTRL, NP) else None,
        fact=load_head(Binary, "fact") if diagnostic or arm in (HYBRID, PURE) else None,
        time=load_head(Binary, "time") if diagnostic or arm == HYBRID else None,
        arm=arm,
        w=lock["choices"][key][arm]["w"],
        threshold=lock["threshold"],
    )


def resolve(enc, p, ss, stage):
    ops = [operand(a, p["threshold"]) for a, l, m in stage]
    indices = [i for i, v in enumerate(ops) if v[2]]
    arm = p["arm"]
    values, _ = prompts(enc, p, ss, stage, p["threshold"], [arm], {arm: p["w"]})
    ev = [v + [1] for v in ops]
    detail = []
    for i in indices:
        pr = values[i]
        a, l, m = stage[i]
        act, z = dispatch(p["arm"], pr, l, m, p["w"])
        ev[i][-1] = act
        detail.append([i, pr, z])
    return ev, detail


def infer(enc, p, ss):
    es = enc.encode(ss)
    first = stage1(enc, p, batches(ss, es), len(ss))
    ev, info = resolve(enc, p, ss, first)
    return dict(events=ev, stage=first, scores=info, lens=[len(e.ids) for e in es])


def scan_chunks(state, ev):
    return torch.cat([scan(state, x[None])[0] for x in cuda(ev).split(256)]).tolist()


def length_bank(seed):
    return dict(
        zip(textbank("instruct", seed), next(load(root("instruct", seed) + ".lengths.gz")), strict=True)
    )
