import os, sys, json, hashlib, gc, time
from pathlib import Path
import numpy as np
import torch
import torch.nn.functional as F
from torch import nn
from safetensors import safe_open
from safetensors.torch import save_file, load_file
from data import hub, check, save, digest
from lens import extract, project

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
WORK = Path(os.environ["WORK"])
A = Path(os.environ["BASE"])
V = Path(os.environ["V1"])
sys.path.append(str(V))
import dory_lut4_v4 as rt


def read(path):
    return json.loads(path.read_text())


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


pins = read(HERE / "pins.json")
root = (
    hub
    / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots"
    / pins["revision"]
)
norm = "model.norm_f.weight"


def train():
    y = np.load(WORK / "train.npy")
    check(digest(y.tobytes()) == pins["sha256"], "corpus")
    return torch.from_numpy(y)


def ids(y):
    return F.pad(y[:, :-1], (1, 0), value=1).cuda()


def cleanup():
    gc.collect()
    torch.cuda.synchronize()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    n = torch.cuda.memory_allocated()
    print("post_cleanup_allocated_bytes", n)
    check(n == 0, "CUDA cleanup")
    return n


class Store:
    def __init__(self, root):
        index = root / "model.safetensors.index.json"
        self.paths = read(index)["weight_map"] if index.exists() else {}
        self.root = root
        self.open = {}

    def __getitem__(self, key):
        path = self.root / self.paths.get(key, "model.safetensors")
        if path not in self.open:
            self.open[path] = safe_open(path, framework="pt", device="cpu")
        return self.open[path].get_tensor(key)


class Fetch(nn.Module):
    def __init__(self, weight, embedding=False):
        super().__init__()
        self.table = weight
        self.embedding = embedding
        self.register_buffer(
            "weight", torch.empty(0, device="cuda", dtype=torch.bfloat16)
        )

    def forward(self, x):
        return (
            self.table[x.cpu()].cuda()
            if self.embedding
            else F.linear(x, self.table.cuda(non_blocking=True))
        )


def teacher():
    m = rt.architecture(V, read(root / "config.json"))
    store = Store(root)
    check(set(dict(m.named_parameters())) == set(store.paths), "teacher")
    for name, param in list(m.named_parameters()):
        p, leaf = name.rsplit(".", 1)
        w = store[name]
        check(w.shape == param.shape and w.dtype == torch.bfloat16, name)
        embed = p == "model.embed_tokens"
        if embed or (
            leaf == "weight"
            and ".mixer." in p
            and p.endswith("_proj")
            and (
                not 14 <= int(p.split(".")[2]) < 38
                or p.endswith(("up_proj", "down_proj"))
            )
        ):
            parent, child = p.rsplit(".", 1)
            setattr(m.get_submodule(parent), child, Fetch(w, embed))
        else:
            m.get_submodule(p).register_parameter(
                leaf, nn.Parameter(w.cuda(), requires_grad=False)
            )
    return m.eval()


def prepare_teacher():
    m = teacher()
    h = []
    for j, b in enumerate(train().split(8)):
        h.append(m.model(input_ids=ids(b), num_loops=4)[0].cpu())
        print("teacher batch", j)
    file = WORK / "states.safetensors"
    save_file({"h": torch.cat(h)}, file)
    return dict(states=sha(file))


def reference():
    f = WORK / "states.safetensors"
    check(sha(f) == read(RES / "teacher.json")["result"]["states"], "reference")
    return load_file(f)["h"]


def weight(m):
    return torch.cat(
        [m.lm_head.rows(i, i + 8192, torch.bfloat16) for i in range(0, 131072, 8192)]
    )


def validate(m, key):
    idx = pins[key]
    h = extract(m, {key: train()[idx]}, False)[0][key]
    t = reference()[idx].flatten(0, 1)
    y = train()[idx].flatten()
    W = weight(m)
    T = Store(root)["lm_head.weight"].cuda()
    obs = []
    for a, b, c in zip(t.split(32), h.split(32), y.split(32), strict=True):
        p = F.linear(a.cuda(), T).float().log_softmax(1)
        q = project(b.cuda(), W).float().log_softmax(1)
        obs.append(
            torch.stack(
                [
                    (p.exp() * (p - q)).sum(1, dtype=torch.double),
                    -q.gather(1, c.cuda()[:, None]).flatten(),
                ],
                1,
            )
        )
    rows = torch.cat(obs).reshape(-1, 256, 2).mean(1)
    kl, nll = rows.mean(0).tolist()
    return dict(
        kl=kl,
        nll=nll,
        ppl=float(np.exp(nll)),
        objective=kl + 0.05 * nll,
        windows=rows.tolist(),
    )


def controls():
    out = {}
    for tag, f in [("A", A), ("v1", V)]:
        m = rt.load_packed(f, "cuda")
        out[tag] = {k: validate(m, k) for k in ("hyper", "selection")}
        print(tag, out[tag]["selection"]["kl"])
        del m
        cleanup()
    err = abs(out["v1"]["selection"]["kl"] - pins["validation"]["balanced"])
    check(err < 1e-6, "v1 KL")
    return dict(scores=out, error=err)
