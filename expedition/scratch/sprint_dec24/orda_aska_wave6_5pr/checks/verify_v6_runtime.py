"""CPU-only reproduction of the two v6 findings and their failure boundaries."""
import importlib.util
import os
from pathlib import Path
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["WEIGHTS"] = "0"
os.environ["TRITON_INTERPRET"] = "1"
os.environ["HF_HUB_OFFLINE"] = "1"

import torch

path = Path(__file__).resolve().parents[1] / "wt_kernels_56/studies/wd-csd-v6/wd_csd_v6_triton.py"
spec = importlib.util.spec_from_file_location("v6", path)
v6 = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = v6
spec.loader.exec_module(v6)
torch.set_num_threads(1)

baseline = "--baseline" in sys.argv
q = torch.ones((1, 1, 64), device="cpu")
k = torch.ones((1, 1, 16, 64), device="cpu")
v = torch.arange(1, 1025, device="cpu", dtype=torch.float32).reshape_as(k)


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def rejected(action, message):
    try:
        action()
    except ValueError as exc:
        require(message in str(exc), str(exc))
        return True
    return False


def make_bound(index, **kwargs):
    return v6.bind_v6_decode(q, index, max_splits=1, **kwargs)


mode = "int8k_int4v"
for mode in ("int8_cluster", "int8_token", "int8k_int4v"):
    for field in ("ks", "vs", "vz"):
        index = v6.build_v6_index(k, v, block=16, mode=mode)
        bound = make_bound(index)
        getattr(index, field).add_(1)
        require(rejected(lambda: make_bound(index), "MAC/version") != baseline, (mode, field, "bind"))
        if baseline:
            # Isolate host checks from interpreter support.
            bound._launch_screen = lambda: None
            bound._launch_compact = lambda: None
            bound._launch_gather = lambda: None
            bound._launch_reduce = lambda: None
        require(rejected(bound.run, "MAC/version") != baseline, (mode, field, "run"))
print("INDEX_MUTATION_BIND_AND_RUN=9/9")

index = v6.build_v6_index(k, v, block=16, mode="bf16")
invalid = (
    ("scale", float("nan")), ("scale", float("inf")), ("scale", -float("inf")),
    ("scale", 0), ("scale", -1), ("scale", 2**-150), ("scale", 2**128),
    ("margin", float("nan")), ("margin", float("inf")), ("margin", -float("inf")),
    ("margin", -1), ("margin", -(2**-150)), ("margin", 2**128),
)
if baseline:
    require(not rejected(lambda: make_bound(index, scale=float("nan")), "scale"), "NaN scale unexpectedly rejected")
    require(not rejected(lambda: make_bound(index, margin=float("nan")), "margin"), "NaN margin unexpectedly rejected")
    for param in ("scale", "margin"):
        bound = make_bound(index, **{param: float("nan")})
        out = bound.run()
        require(torch.count_nonzero(out).item() == 0 and bound.ws.poison.item() == 0, param)
    print("NAN_SCALE_AND_MARGIN_SILENT_ZERO=2/2")
else:
    for key, val in invalid:
        require(rejected(lambda: make_bound(index, **{key: val}), key), (key, val))
    print(f"INVALID_HOST_SCALARS={len(invalid)}/{len(invalid)}")
    # Feed the launchers directly to exercise defensive device-side guards in the CPU interpreter.
    for exact_pivot in (False, True):
        for field in ("s_val", "m_val"):
            bound = make_bound(index, exact_pivot=exact_pivot, scale=1, margin=0)
            out = bound.run()
            require(torch.isfinite(out).all().item() and bound.ws.counts.item() == 1, "valid control")
            setattr(bound, field, float("nan"))
            out = bound.run()
            require(torch.isnan(out).all().item() and bound.ws.poison.item() == 1, (exact_pivot, field))
    print("CPU_INTERPRETER_VALID_AND_POISON=4/4")

    class MockGraph:
        calls = 0

        def replay(self):
            self.calls += 1

    mock = MockGraph()
    wrapper = v6.CUDAGraphV6(mock, bound.out_view, index)
    require(wrapper.replay() is bound.out_view, "valid replay")
    index.bscale.add_(1)
    require(rejected(wrapper.replay, "MAC/version") and mock.calls == 1, "stale replay")
    print("GRAPH_REPLAY_HOST_GUARD=PASS")
