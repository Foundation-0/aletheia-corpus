import sys, os, time, gc, subprocess
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *


def launch():
    check(
        os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
        and os.environ.get("HF_HUB_OFFLINE") == "1",
        "guard",
    )
    job, *args = sys.argv[1:]
    out = RES / ("_".join([job, *args]) + ".json")
    subprocess.run(
        ["sha256sum", "--quiet", "-c", "results/protocol.sha256"], check=True
    )
    if job in ("reference_job", "evaluate", "cold"):
        from lock import verify

        verify()
    else:
        check(not (HERE / "freeze.sha256").exists(), "frozen")
    check(sha(OLD / "cal.json") == read(RES / "inputs.json")[str(OLD / "cal.json")], "calibration")
    check(job in ("norm","reference_job","evaluate","cold"),"unknown job")
    for filename, expected in read(RES/"inputs.json").items():
        if Path(filename).name != FILE:
            check(sha(Path(filename)) == expected, filename)
    os.environ["XDG_CACHE_HOME"]=str(TMP)
    import torch

    start = time.time()
    torch.cuda.init()
    gpu = torch.cuda.get_device_name()
    check("3080 Laptop" in gpu and torch.cuda.device_count() == 1, "GPU")
    receipt = dict(device=gpu, protocol=sha(HERE / "PROTOCOL.md"))
    try:
        with torch.inference_mode():
            receipt["result"] = __import__(job).run(read(OLD / "cal.json"), *args)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch._C._cuda_clearCublasWorkspaces()
        torch.cuda.empty_cache()
        receipt.update(
            peak_mib=torch.cuda.max_memory_allocated() / 2**20,
            cleanup_bytes=torch.cuda.memory_allocated(),
            oom=torch.cuda.memory_stats()["num_ooms"],
            seconds=time.time() - start,
        )
        print(
            out.name, receipt["cleanup_bytes"], receipt["peak_mib"], receipt["seconds"]
        )
        save(out, receipt)
        check(receipt["cleanup_bytes"] == receipt["oom"] == 0, "CUDA")


if __name__ == "__main__":
    launch()
