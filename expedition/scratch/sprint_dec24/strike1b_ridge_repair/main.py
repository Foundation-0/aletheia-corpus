import hashlib
import os
import traceback
import zipfile
from pathlib import Path

import bench
import language
import recall
from checks import check
from common import SEEDS, emit, sync, t
from corpus import corpus


def execute():
    assert os.environ.get("STRIKE1B_REMOTE") == "1"
    t.set_num_threads(2)
    t.backends.cuda.matmul.allow_tf32 = False
    t.backends.cudnn.allow_tf32 = False
    device = t.cuda.get_device_name()
    assert "L4" in device and t.cuda.device_count() == 1
    start = sync()
    source = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(Path(".").glob("*.py"))
    }
    emit(
        "start",
        gpu=device,
        torch=t.__version__,
        cuda=t.version.cuda,
        source=source,
        tf32=False,
    )
    with zipfile.ZipFile("/inputs/cpython.zip") as z:
        for name in z.namelist():
            assert name.endswith(".py") and Path(name).parent in (
                Path("."),
                Path("email"),
            )
        z.extractall("data")
    docs = corpus(Path("data"))
    emit("audit", corpus={key: m for key, (_, m) in docs.items()}, **check("cuda"))
    train, test = [docs[k][0] for k in ("train", "test")]
    small = [language.encode(d, 2048, 4) for d in (train, test)]
    large = [language.encode(d, 4096, 2) for d in (train, test)]
    banks = [recall.snippets(d) for d in (train, test)]
    failures = []

    def task(fn, *args):
        try:
            emit(
                "running", fn=fn.__module__, label=str(args[2:]), elapsed=sync() - start
            )
            fn(*args)
        except Exception as exc:
            traceback.print_exc()
            failures.append([fn.__module__, str(args[2:]), str(exc)[:400]])
            emit("error", detail=failures[-1])
            t.cuda.empty_cache()

    task(bench.run)
    kinds = ["window", "delta", "hybrid"]
    for i, seed in enumerate(SEEDS):
        task(language.fit, *small, "repaired", seed, 2048)
        for kind in kinds[i:] + kinds[:i]:
            task(language.fit, *large, kind, seed, 4096)
        for kind in kinds[i:] + kinds[:i]:
            task(recall.fit, *banks, kind, seed)
    elapsed = sync() - start
    # Optional paired arms are scheduled only after the four required gates.
    if elapsed < 1160:
        for seed in SEEDS:
            for kind in ["gamma", "nope"]:
                if sync() - start < 1640:
                    task(language.fit, *small, kind, seed, 2048)
    files = [str(p) for p in Path(".").rglob("*") if p.is_file() and p.suffix != ".py"]
    emit(
        "done",
        seconds=sync() - start,
        peak_bytes=t.cuda.max_memory_allocated(),
        errors=failures,
        extra_files=files,
        weights=0,
    )
    assert not files and not failures


if __name__ == "__main__":
    execute()
