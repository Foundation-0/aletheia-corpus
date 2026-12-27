"""Guarded linear-only microbenchmark. No model forward, cache or generated tokens."""
import json
from pathlib import Path
import subprocess
import sys
import time
sys.path.insert(0, str(Path(__file__).resolve().parent))
import eval_nanbeige43_v2 as ev
import torch

sp = ev.sp


def measure(invoke, sampler, repeats):
    for _ in range(64):
        invoke()
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    start = time.monotonic()
    for _ in range(repeats):
        invoke()
    torch.cuda.synchronize()
    end = time.monotonic()
    sampler.through(end)
    samples = tuple(sampler.samples)
    first = max(i for i, s in enumerate(samples) if s.t <= start)
    last = next(i for i, s in enumerate(samples) if s.t >= end)
    samples = samples[first:last+1]
    stats = ev.energy(samples, start, end, repeats, sampler.source)
    stats["energy_j_per_sweep"] = stats.pop("energy_j_per_tok")
    stats.pop("energy_tok_per_j")
    stats.update(window="layer 0 seven independent BF16 M=1 projections per sweep",
                 sweeps=repeats, seconds=end-start, ms_per_sweep=1000*(end-start)/repeats,
                 peak_sampled_board_mib=max(s.memory_mib for s in samples),
                 peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
                 trace_columns=ev.Sample._fields, trace=[s._replace(t=s.t-start) for s in samples])
    print(stats["ms_per_sweep"], "ms", stats["energy_j_per_sweep"], "J")
    return stats


@torch.inference_mode()
def benchmark(uuid):
    torch.manual_seed(ev.SEED)
    torch.use_deterministic_algorithms(True)
    tier = sp.TIERS[1]
    pairs = []
    with sp.safe_open(ev.ROOT/tier/"model.safetensors", framework="pt", device="cpu") as ck:
        for spec in sp.layout(tier):
            if not spec.name.startswith("model.layers.0.") or spec.kind != 2:
                continue
            parts = [ck.get_tensor(key).cuda() for key in spec.keys]
            layer = sp.PackedLinear(spec, *parts, torch.bfloat16)
            x = torch.randn(1, 1, layer.in_features, device="cuda").bfloat16()
            pairs.append((layer, x))
    sp.require(len(pairs) == 7, "layer coverage")

    def dense():
        return [torch.nn.functional.linear(x, layer.decode_rows(0, layer.out_features, x.dtype))
                for layer, x in pairs]

    def fused():
        return [layer(x) for layer, x in pairs]

    with ev.Sampler(uuid) as sampler:
        result = {"dense": measure(dense, sampler, 512)}
        torch.cuda.empty_cache()
        result["fused"] = measure(fused, sampler, 2048)
        graph = torch.cuda.CUDAGraph()
        with torch.cuda.graph(graph, stream=torch.cuda.current_stream()):
            captured = fused()
        graph.replay()
        sp.require(all(torch.equal(a, b) for a, b in zip(captured, fused(), strict=True)),
                   "graph and eager output mismatch")
        result["graph"] = measure(graph.replay, sampler, 2048)
    return result


if __name__ == "__main__":
    props = ev.gpu_setup()
    uuid = subprocess.check_output(["nvidia-smi", "--id=0", "--query-gpu=uuid",
                                    "--format=csv,noheader"], text=True, timeout=10).strip()
    with torch.cuda.stream(torch.cuda.Stream()):
        result = benchmark(uuid)
    result.update(gpu=props.name, uuid=uuid, post_cleanup_allocated_bytes=ev.cleanup(),
                  runtime_sha256=sp.sha256(Path(sp.__file__)), seed=ev.SEED)
    Path(sys.argv[1]).write_text(json.dumps(result, allow_nan=False, indent=2)+"\n")
