"""Canonical receipts, offline pins, and local operator imports."""
import gzip
import hashlib
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CFG = json.loads((HERE / "stage1_e.json").read_bytes())
BASE = Path(CFG["base"]["snapshot"])
ROOT = Path(CFG["output"])
DOMAINS = ("math", "sci", "code")
TEACHER = "teacher_28l"
DET = "rsi_zoo_det_28l"
FULL = "rsi_zoo_full_28l"
UNIFORM = "uniform_search"
SEEDS = tuple(CFG["search"]["seeds"])
SPEC = HERE / "stage1_e.json"
ADAPTERS = ROOT / CFG["checkpoints"]["adapters"]
FREEZE = ROOT / CFG["checkpoints"]["freeze"]
EVIDENCE = ROOT / CFG["checkpoints"]["evidence"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def canonical(value):
    return (json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n").encode()


def read_json(path):
    return json.loads(Path(path).read_bytes())


def emit(path, value):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=f".{path.name}.", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(canonical(value))
            stream.flush()
            os.fsync(stream.fileno())
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_file(path, expected):
    require(Path(path).is_file(), f"missing pinned source: {path}")
    actual = file_hash(path)
    require(actual == expected, f"SHA-256 drift: {path}")
    return actual


def offline(*, cpu=False):
    require(os.environ.get("HF_HUB_OFFLINE") == "1", "HF_HUB_OFFLINE=1 is required")
    if cpu:
        require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CUDA_VISIBLE_DEVICES must be empty")


def verify_base(*, full):
    require(full is True, "full raw-byte base verification is mandatory")
    pin = CFG["base"]
    weight = BASE / pin["weight_file"]
    require(BASE.name == pin["revision"], "base snapshot revision drift")
    require(weight.resolve(strict=True).name == pin["xet_blob_id"], "Xet object ID drift")
    verify_file(weight, pin["weight_sha256"])
    for name, sha in pin["sha256"].items():
        verify_file(BASE / name, sha)
    verify_file(HERE / "LICENSE", pin["sha256"]["LICENSE"])
    config = read_json(BASE / "config.json")
    require(config["architectures"] == ["Qwen2ForCausalLM"] and config["model_type"] == "qwen2"
            and config["num_hidden_layers"] == 28 and config["tie_word_embeddings"]
            and config["torch_dtype"] == "bfloat16" and "auto_map" not in config, "base geometry drift")
    with weight.open("rb") as stream:
        length = int.from_bytes(stream.read(8), "little")
        require(0 < length < 1_000_000, "invalid safetensors header length")
        header = stream.read(length)
    require(digest(header) == pin["weight_header_sha256"]
            and weight.stat().st_size == pin["weight_bytes"], "base header or size drift")
    return pin["weight_sha256"]


def load_witness():
    lock = CFG["data"]["witness"]
    verify_file(HERE / "partitions_e.json.gz", lock)
    return json.loads(gzip.decompress((HERE / "partitions_e.json.gz").read_bytes()))


def verify_operators():
    for pin in CFG["operators"].values():
        checkout = (HERE / pin["clone"]).resolve()
        head = subprocess.run(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                              check=True, capture_output=True, text=True, timeout=3.0).stdout.strip()
        require(head == pin["revision"], f"revision drift: {checkout}")
        for name, sha in pin["files"].items():
            verify_file(checkout / name, sha)
            committed = subprocess.run(["git", "-C", str(checkout), "show", f"{head}:{name}"],
                                       check=True, capture_output=True, timeout=3.0)
            require(digest(committed.stdout) == sha, f"committed operator bytes drift: {name}")
        verify_file(HERE / pin["license_copy"], pin["files"][pin["license_path"]])
    zoo = CFG["operators"]["zoo"]
    verify_file(HERE / zoo["lineage"], zoo["gate_sha256"])


def pinned_import(repo, name):
    location = (HERE / CFG["operators"][repo]["clone"]).resolve()
    sys.path.insert(0, str(location))
    module = importlib.import_module(name)
    require(Path(module.__file__).resolve().is_relative_to(location), f"unexpected {name} import")
    return module


def load_lineage():
    path = (HERE / CFG["operators"]["zoo"]["lineage"]).resolve()
    sys.path.insert(0, str(path.parent))
    module = importlib.import_module(path.stem)
    require(Path(module.__file__).resolve() == path, "unexpected lineage import")
    return module


def workspace_inventory():
    extensions = {".safetensors", ".bin", ".pt", ".pth", ".npy", ".npz"}
    root = Path(CFG["workspace"])
    paths = []
    for parent, directories, files in os.walk(root):
        directories[:] = [name for name in directories if name != ".git"]
        prefix = os.path.relpath(parent, root)
        paths.extend(os.path.join(prefix, name) for name in files if Path(name).suffix in extensions)
    return dict(count=len(paths), sha256=digest(canonical(sorted(paths))))


def weights_in_workspace():
    # Blueprint D's WEIGHTS receipt counts new files. Require the complete
    # existing path inventory to agree, including wheels' test fixtures.
    return 0 if workspace_inventory() == CFG["workspace_inventory_baseline"] else 1


def seeded_arm(family, seed):
    return f"{family}_{seed}"
