"""Time the complete calibration schedule on full-shape synthetic FP32 inputs."""
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pilot_a2_stage1 as p


def main():
    np = p.np
    rng = np.random.Generator(np.random.PCG64(420))
    size = 32768
    base = rng.standard_normal((size, 256), dtype=np.float32)
    winners = rng.integers(256, size=size)
    base[np.arange(size), winners] += rng.uniform(4, 13, size=size).astype(np.float32)
    z = rng.standard_normal((size, p.RANK), dtype=np.float32)
    b = rng.standard_normal((256, p.RANK), dtype=np.float32) * np.float32(.05)
    labels = np.where(rng.random(size) < .6, winners, rng.integers(256, size=size)).reshape(256, 128)
    timings = {}
    clock = time.monotonic
    cal = p.Calibration((base, z), b, labels)
    initial = np.ones(p.RANK, dtype=np.float32)
    incumbent = cal.incumbent(initial, 1.5)
    for kind in ("coordinate", "uniform"):
        start = clock()
        for idx in range(64):
            gains = initial.copy()
            gains[idx % p.RANK] = 0
            if kind == "coordinate":
                result = cal.flip(gains, 1.5, incumbent, idx % p.RANK, -1)
                p.require(np.isfinite(result), "nonfinite benchmark score")
            else:
                result = cal.score(gains, 1.5)
                p.require(np.isfinite(result), "nonfinite benchmark score")
        timings[kind + "_64_single_worker_seconds"] = clock() - start
    start = clock()
    models = p.calibrate((base, z), b, labels, p.SEARCH["cpu_workers"])
    timings["full_schedule_seconds"] = clock() - start
    p.require(len(models) == len(p.ARM_NAMES), "invalid complete schedule")
    print(json.dumps(dict(rows=256, positions=size, vocab=256, workers=p.SEARCH["cpu_workers"],
                          models=len(models), timings=timings), sort_keys=True))


if __name__ == "__main__":
    main()
