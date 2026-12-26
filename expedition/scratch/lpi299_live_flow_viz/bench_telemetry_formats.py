import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import telemetry_engine as e

prompts = [
    "The capital of France is",
    "If 3x + 5 = 20, then x =",
    "The horse raced past the barn",
]
import statistics
import time
import json
import resource
import torch


def compact(x):
    if isinstance(x, list):
        return [compact(v) for v in x]
    return float(format(x, ".5g")) if isinstance(x, float) else x


def replay(ids, rows, ab, prompt, t):
    frame = e.packet(ids, rows, 3, ab)
    frame.update(prompt=prompt, position=ids.numel() - 1)
    for r in frame["layers"]:
        for k in r:
            r[k] = compact(r[k][-1:])
            if k in ("neurons", "firing"):
                r[k][0] = r[k][0][:8]
        r["label"] = t.decode([r["top"][0][0]])
        r["alternative"] = t.decode([r["altTop"][0]])
    return frame


def measure(ids, rows, full, ab, z):
    sizes = {}
    layout = {}
    for codec in ("json", "fp16", "int8", "dense"):
        start = time.perf_counter()
        if codec == "json":
            data = e.encode(e.packet(ids, rows, z, ab))
            length = len(data)
        else:
            fields = [r | d for r, d in zip(rows, full)] if codec == "dense" else rows
            stream = e.binary(ids, fields, z, ab, codec)
            data = next(stream)
            length = len(data) + sum(map(len, stream))
        sizes[codec] = [length, (time.perf_counter() - start) * 1000]
        if codec == "dense":
            n = int.from_bytes(data[:4], "little")
            layout = json.loads(data[4 : 4 + n])["fields"]
    return dict(sizes=sizes, layout=layout)


@torch.inference_mode()
def run():
    m, t = e.load()
    bases = e.geometry(m)
    stats = []
    frames = []
    for prompt in prompts:
        ids = t(prompt, return_tensors="pt").input_ids

        def baseline():
            return m(ids, use_cache=False).logits

        original = baseline()
        rows, full, ab, checks = e.capture(m, ids, bases, 3, True)
        if not torch.equal(original[0], full[-1]["logits"]):
            raise RuntimeError("instrumentation changed logits")
        frames.append(replay(ids, rows, ab, prompt, t))
        del rows, full
        result = dict(tokens=ids.numel(), checks=checks, zoom={})
        for z in range(-1, 4):
            times = []
            for _ in range(3):
                start = time.perf_counter()
                if z < 0:
                    baseline()
                else:
                    rows, full, ab = e.capture(m, ids, bases, z)
                times.append((time.perf_counter() - start) * 1000)
                if z >= 0 and _ < 2:
                    del rows, full
            result["zoom"][z] = dict(times=times, median=statistics.median(times))
            if z >= 0:
                result["zoom"][z].update(measure(ids, rows, full, ab, z))
                del rows, full
            print(prompt, z, times, flush=True)
        stats.append(result)
    sample = e.encode(dict(model=e.MODEL, revision=e.SNAP.name, frames=frames))
    print("sample", len(sample))
    rss = resource.getrusage(0).ru_maxrss
    print("RSS KiB", rss)
    if len(sample) >= 500000 or rss >= 3 * 1024**2:
        raise RuntimeError("budget exceeded")
    (e.ROOT / "sample_capture_3prompts.json").write_bytes(sample)
    (e.ROOT / "measurements.json").write_bytes(
        e.encode(
            dict(
                results=stats,
                rssKiB=rss,
                parameters=sum(p.numel() for p in m.parameters()),
            )
        )
    )


if __name__ == "__main__":
    run()
