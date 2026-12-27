import os, sys, gc
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from cdqi_1m_protocol import canonical, require, digest as digest
from cdqi_1m_telemetry import Monitor, NVML, integrate
import torch


def save(name, doc):
    with (ROOT / name).open("x") as f:
        print(canonical(doc), file=f)


def execute(tag, job):
    require(
        sys.flags.isolated
        and sys.dont_write_bytecode
        and all(
            os.environ.get(k) == v
            for k, v in dict(
                ALETHEIA_RESOURCE_GUARD_ACTIVE="1",
                ALETHEIA_POOL_NAME="heavy",
                WEIGHTS="0",
                CUDA_VISIBLE_DEVICES="0",
                HF_HUB_OFFLINE="1",
                PYTHONDONTWRITEBYTECODE="1",
                PYTORCH_CUDA_ALLOC_CONF="expandable_segments:True",
                CUBLAS_WORKSPACE_CONFIG=":4096:8",
            ).items()
        ),
        "guard",
    )
    torch.use_deterministic_algorithms(True)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    sampler = NVML()
    props = torch.cuda.get_device_properties(0)
    require(
        props.name == "NVIDIA GeForce RTX 3080 Laptop GPU"
        and torch.cuda.is_bf16_supported()
        and str(props.uuid).removeprefix("GPU-").lower() == sampler.uuid[4:].lower(),
        "identity",
    )
    torch.cuda.set_per_process_memory_fraction(4608 * 2**20 / props.total_memory, 0)
    with Monitor(sampler) as monitor:
        s = torch.cuda.Stream()
        with torch.cuda.stream(s):
            doc = job(monitor)
        torch.cuda.synchronize()
        gc.collect()
        torch.cuda.empty_cache()
        doc.update(
            residual_bytes=torch.cuda.memory_allocated(),
            peak_reserved_mib=torch.cuda.max_memory_reserved() / 2**20,
        )
    sampler.call("nvmlShutdown")
    energy = integrate(monitor.points, doc["steps"] * 2048)
    doc.update(
        schema="cdqi-1m-r2",
        tag=tag,
        energy=energy,
        gpu=props.name,
        uuid=sampler.uuid,
        torch_version=str(torch.__version__),
        WEIGHTS=0,
    )
    save(tag + ".json", doc)
    print(tag, energy, doc["residual_bytes"], flush=True)
