import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import *


def execute(stage):
    if stage == "teacher":
        return prepare_teacher()
    if stage == "controls":
        return controls()
    if stage in ("jacobi", "gs90", "gs100"):
        from fit import sweep

        return sweep(stage)
    from study import run

    return run(stage)


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    stage = sys.argv[1]
    props = torch.cuda.get_device_properties(0)
    check("3080 Laptop" in props.name, "board")
    torch.cuda.set_per_process_memory_fraction(6800 * 2**20 / props.total_memory)
    torch.set_float32_matmul_precision("highest")
    torch.manual_seed(20261226)
    start = time.monotonic()
    with torch.no_grad():
        result = execute(stage)
    info = dict(
        board=props.name,
        torch=str(torch.__version__),
        seconds=time.monotonic() - start,
        peak_mib=torch.cuda.max_memory_allocated() / 2**20,
        cleanup_bytes=cleanup(),
    )
    print(stage, info)
    save(RES / (stage + ".json"), dict(result=result, **info))
