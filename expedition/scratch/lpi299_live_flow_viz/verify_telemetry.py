"""R4 replay equivalence check. Run after benchmarking from this directory."""

import runpy

b = runpy.run_path("bench_telemetry_formats.py")
e = b["e"]
m, t = e.load()
bases = e.geometry(m)
frames = []
for prompt in b["prompts"]:
    ids = t(prompt, return_tensors="pt").input_ids
    for z in [0, 1, 2, 3] if not frames else [3]:
        rows, full, ab, *check = e.capture(m, ids, bases, z, z == 3)
        if z == 3:
            frames.append(b["replay"](ids, rows, ab, prompt, t))
            for r in full:
                del r["check64"]
        b["measure"](ids, rows, full, ab, z)
        del rows, full
sample = e.encode(dict(model=e.MODEL, revision=e.SNAP.name, frames=frames))
print("sample", len(sample), e.resource.getrusage(0).ru_maxrss)
if sample != (e.ROOT / "sample_capture_3prompts.json").read_bytes():
    raise RuntimeError("sample mismatch")
