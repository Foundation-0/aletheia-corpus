"""LPI-420. Local study locks + original causal byte model. Only --stage1 enables CUDA.

The lag statistic follows Matthew C. Wright / Monolithic, enuminous/Moth
af1fe45498a4e363441443e3b01aa162977f1bb1, features.py. Attention,
the sham and the training protocol are new experiments. See NOTICES.md.
"""
import argparse
import gzip
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
VENV = Path("[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu")
SPEC = "8f691ae2993af75d4900bd2aad9c3866931e5e02b113b8ff28b63e54157919bf"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    require(digest(data) == expected, f"content drift at {path}")
    return json.loads(data)


def canonical(obj):
    return json.dumps(obj, allow_nan=False, sort_keys=True, separators=(",", ":"))


def emit(path, obj):
    with path.open("x") as out:
        print(canonical(obj), file=out)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--dry-run", action="store_true")
    modes.add_argument("--stage1", action="store_true", help="future GPU run only")
    modes.add_argument("--study", choices=("gsm", "arc", "web"), help="frozen CPU replay")
    args = parser.parse_args()
    if not args.stage1:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
    os.environ.update(HF_HUB_OFFLINE="1", CUBLAS_WORKSPACE_CONFIG=":4096:8")
    if Path(sys.prefix) != VENV:
        flags = ["-I", "-B", *(["-O"] * sys.flags.optimize)]
        for option in sys.warnoptions:
            flags.extend(["-W", option])
        exe = str(VENV / "bin/python3")
        os.execv(exe, [exe, *flags, str(Path(__file__).resolve()), *sys.argv[1:]])
    return args


if __name__ == "__main__":
    args = arguments()

import numpy as np
import pyarrow.parquet as parquet
import torch
from torch import nn
import torch.nn.functional as F

CFG = checked(HERE / "stage1_v1_1.json", SPEC)
M, OPT, GATE = CFG["model"], CFG["optimizer"], CFG["gate"]
ROOT = Path(CFG["output"])
SCRIPT = digest(Path(__file__).read_bytes())
ARMS = tuple(CFG["arms"])
LOCKS = CFG["studies"]


def read_plan(name):
    if name == "train":
        return CFG["train"]
    return checked(HERE / "studies" / (name + ".json"), LOCKS[name])


def records(path, field, order):
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf8") as rows:
            for line in rows:
                yield json.loads(line)[field]
    else:
        rows = parquet.read_table(path, columns=[field], use_threads=False)[field].to_pylist()
        yield from reversed(rows) if order == "reverse" else rows


def dataset(plan):
    path, width = Path(plan["path"]), M["context"] + 1
    require(plan["width"] == width and plan["field"] in ("text", "question"), "schema")
    require(digest(path.read_bytes()) == plan["sha256"], f"source drift at {path}")
    chosen = {}
    for text in records(path, plan["field"], plan["order"]):
        raw = text.encode(plan["encoding"])
        gap = len(raw) - width
        if gap < 0:
            continue
        start = {"prefix": 0, "suffix": gap, "center": gap // 2}[plan["cut"]]
        chosen[raw[start:start + width]] = None
        if len(chosen) == plan["count"]:
            break
    require(len(chosen) == plan["count"], "insufficient distinct rows")
    return list(chosen)


def tensor(rows):
    return torch.tensor([list(row) for row in rows], dtype=torch.long, device="cpu")


def load_inputs():
    data, receipt, seen = {}, {}, set()
    for name in ("train", *LOCKS):
        plan = read_plan(name)
        rows = dataset(plan)
        # Conflict is fatal. No outcome- or cross-corpus-dependent resampling.
        grams = {r[i:i + 64] for r in rows for i in range(len(r) - 63)}
        require(seen.isdisjoint(grams), f"shared 64-byte fragment in {name}")
        seen.update(grams)
        receipt[name] = dict(path=plan["path"], rows=len(rows), root=plan["root"],
                             artifact=plan["sha256"], study=plan.get("study", "training"),
                             selected=digest(b"".join(rows)))
        data[name] = tensor(rows)
    for key in ("root", "artifact", "study", "selected"):
        require(len({r[key].casefold() for r in receipt.values()}) == 4, "alias " + key)
    return data, receipt


def similarities(x):
    """[B,T,C] -> four [B,T] trailing statistics. Index t uses only positions <= t."""
    t = x.shape[1]
    w = max(M["lags"])
    count = torch.arange(1, t + 1, device=x.device).clamp_max(w).view(1, -1, 1)
    trend = F.pad(x, (0, 0, w - 1, 0)).unfold(1, w, 1).sum(-1) / count
    d = x - trend
    result = []
    for lag in M["lags"]:
        scale = d.unfold(1, lag, 1)[:, 1:].std(-1, correction=1)
        diff = (d[:, lag:] - d[:, :-lag]).abs()
        r = torch.exp(-diff / (scale + 1e-8)).mean(-1)
        result.append(F.pad(r, (lag, 0)))
    return result


def attention_bias(x, mix):
    # Compute both routes for every arm, even when both coefficients are zero.
    total = 0
    for lag, r in zip(M["lags"], similarities(x)):
        paired = mix[0] * r + mix[1] * F.pad(r[:, :-1], (1, 0))
        total = total + torch.diag_embed(paired[:, lag - 1:].pow(4), offset=1 - lag)
    return M["strength"] * total


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        d = M["width"]
        self.norm = nn.LayerNorm(d)
        self.qkv = nn.Linear(d, 3 * d)
        self.out = nn.Linear(d, d)
        self.ff = nn.Sequential(nn.LayerNorm(d), nn.Linear(d, M["ffn"]),
                                nn.GELU(), nn.Linear(M["ffn"], d))

    def forward(self, x, mask, bias):
        b, t, d = x.shape
        h = M["heads"]
        q, k, v = self.qkv(self.norm(x)).view(b, t, 3, h, d // h).permute(2, 0, 3, 1, 4)
        scores = (q @ k.transpose(-1, -2)) / math.sqrt(d // h)
        if bias is not None:
            scores = torch.cat((scores[:, :1] + bias[:, None], scores[:, 1:]), dim=1)
        a = scores.masked_fill(mask, -math.inf).softmax(-1)
        x = x + self.out((a @ v).transpose(1, 2).reshape(b, t, d))
        return x + self.ff(x)


class ByteModel(nn.Module):
    def __init__(self, arm):
        super().__init__()
        self.tokens = nn.Embedding(M["vocab"], M["width"])
        self.positions = nn.Embedding(M["context"], M["width"])
        self.blocks = nn.ModuleList(Block() for _ in range(M["layers"]))
        self.readout = nn.Sequential(nn.LayerNorm(M["width"]), nn.Linear(M["width"], M["vocab"]))
        # The intervention is a fixed coefficient pair, never a trainable parameter.
        self.mix = tuple(CFG["arms"][arm])
        self.register_buffer("mask", torch.ones(M["context"], M["context"],
                                                dtype=torch.bool).triu(1), persistent=False)

    def forward(self, ids):
        emb = self.tokens(ids)
        bias = attention_bias(emb[:, :, :M["channels"]], self.mix)
        x = emb + self.positions.weight
        for i, block in enumerate(self.blocks):
            x = block(x, self.mask, bias if i == 0 else None)
        return self.readout(x)


def initialized(arm):
    torch.random.default_generator.manual_seed(OPT["seed"])
    model = ByteModel(arm)
    require(sum(p.numel() for p in model.parameters()) == M["parameters"], "parameter mismatch")
    return model


def ordering(size):
    gen = torch.Generator(device="cpu").manual_seed(OPT["seed"])
    return torch.cat([torch.randperm(size, generator=gen) for _ in range(OPT["epochs"])]).view(-1, OPT["batch"])


def losses(model, rows):
    return F.cross_entropy(model(rows[:, :-1]).transpose(1, 2), rows[:, 1:], reduction="none").mean(1)


def dry_checks(train):
    # Scalar reference on a training prefix, with no library rolling-window implementation.
    x = train[:1, :-1].double().unsqueeze(-1)
    raw = x.flatten().tolist()
    d = [v - statistics.mean(raw[max(i - 22, 0):i + 1]) for i, v in enumerate(raw)]
    for lag, curve in zip(M["lags"], similarities(x)):
        for i, v in enumerate(curve.flatten().tolist()):
            ref = 0.0 if i < lag else math.exp(-abs(d[i] - d[i-lag]) /
                                                (statistics.stdev(d[i-lag+1:i+1]) + 1e-8))
            require(abs(v - ref) < 1e-10, "trailing recurrence mismatch")
    signatures, responses = [], set()
    for arm in ARMS:
        model = initialized(arm)
        order = ordering(len(train))
        weights = digest(b"".join(p.detach().numpy().tobytes() for p in model.parameters()))
        signatures.append((weights, digest(order.numpy().tobytes()), len(order)))
        batch = train[order[0]]
        original = batch[:, :-1]
        altered = original.clone()
        altered[:, 64:] = (altered[:, 64:] + 1) % 256
        with torch.no_grad():
            y = model(original)
            require(torch.equal(y[:, :64], model(altered)[:, :64]), "future leakage")
            responses.add(digest(y.numpy().tobytes()))
            bias = attention_bias(model.tokens(original)[:, :, :16], model.mix)
            require((bias.count_nonzero().item() == 0) == (arm == "plain"), "control bypass")
        losses(model, batch).mean().backward()
        require(all(p.grad is not None and torch.isfinite(p.grad).all() for p in model.parameters()),
                "invalid train-only gradient")
    require(len(set(signatures)) == 1 and len(responses) == 3, "parity or inert arm")
    initial, schedule, steps = signatures[0]
    return dict(initial_sha256=initial, order_sha256=schedule, steps=steps,
                matched=True, distinct_forwards=3, prefix_causal=True, scalar_reference=True,
                finite_gradients=True, evaluated_holdouts=False, optimizer_steps_taken=0)


def contrasts(plan, per_row):
    require(set(per_row) == set(ARMS), "missing comparator")
    n = plan["count"]
    samples = np.random.default_rng(plan["seed"]).integers(n, size=(plan["reps"], n))
    values = {arm: np.asarray(rows, dtype=np.float64) for arm, rows in per_row.items()}
    require(all(x.shape == (n,) and np.isfinite(x).all() and (x >= 0).all()
                for x in values.values()), "invalid NLL")
    result = {}
    for arm in ("plain", "sham"):
        delta = values[arm] - values["lag"]
        lower = np.sort(delta[samples].mean(1))[plan["lower_index"]]
        result[arm] = dict(gain=float(delta.mean()), lower=float(lower),
                           CAT=dict(full=float(values["lag"].mean()), ablated=float(values[arm].mean())))
    return result


def summarize(results):
    require(set(results) == set(LOCKS), "incomplete study set")
    groups, effects, gains, bounds = [], [], [], []
    for name in LOCKS:
        per_arm = results[name]
        gain = min(x["gain"] for x in per_arm.values())
        gains.append(gain)
        bounds.extend(x["lower"] for x in per_arm.values())
        effects.append(math.tanh(gain / .02))
        groups.append(dict(id=LOCKS[name], applicable=True, veto_on_failure=True,
                           polarity="positive" if gain > 0 else "negative" if gain < 0 else "neutral"))
    score = statistics.mean(effects) * (1 - min(1., statistics.pstdev(effects)))
    passes = (min(gains) > 0 and min(bounds) > 0 and statistics.mean(gains) >= GATE["min_macro"]
              and score >= GATE["min_score"])
    return dict(TURTLE=dict(evidence_groups=groups, invariant_score=score),
                macro=statistics.mean(gains), outcome="REVIEW_FOR_PROMOTION" if passes else "KILL")


def score_study(name):
    from safetensors.torch import load_file
    plan = read_plan(name)
    rows = dataset(plan)
    frozen = json.loads((ROOT / "freeze.json").read_bytes())
    require(frozen["spec"] == SPEC and frozen["script"] == SCRIPT and
            frozen["inputs"][name]["selected"] == digest(b"".join(rows)), "freeze drift")
    data = tensor(rows)
    per_row = {}
    with torch.inference_mode():
        for arm in ARMS:
            path = ROOT / (arm + ".safetensors")
            require(digest(path.read_bytes()) == frozen["models"][arm], "checkpoint drift")
            model = initialized(arm)
            model.load_state_dict(load_file(str(path), device="cpu"), strict=True)
            model.eval()
            per_row[arm] = torch.cat([losses(model, batch) for batch in data.split(16)]).tolist()
    return dict(study=LOCKS[name], script=SCRIPT, models=frozen["models"], rows=per_row,
                contrasts=contrasts(plan, per_row))


def train_arm(arm, data, start):
    from safetensors.torch import save_file
    model = initialized(arm).to("cuda")
    optimizer = torch.optim.AdamW(model.parameters(), **{k: OPT[k] for k in
                                  ("lr", "betas", "eps", "weight_decay")}, foreach=False)
    for step, idx in enumerate(ordering(len(data))):
        if step % 32 == 0:
            require(time.monotonic() - start < GATE["seconds"], "KILL time")
            require(torch.cuda.max_memory_reserved() <= GATE["peak_gib"] * 2**30, "KILL memory")
        optimizer.zero_grad(set_to_none=True)
        loss = losses(model, data[idx].to("cuda")).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), OPT["clip"], error_if_nonfinite=True)
        optimizer.step()
    state = {k: v.detach().cpu().contiguous() for k, v in model.state_dict().items()}
    require(all(torch.isfinite(t).all() for t in state.values()), "nonfinite weights")
    path = ROOT / (arm + ".safetensors")
    save_file(state, str(path), metadata={"arm": arm, "config": SPEC, "script": SCRIPT})
    return digest(path.read_bytes())


def run_stage(train, receipt, start):
    require(os.environ.get("CUDA_VISIBLE_DEVICES") != "", "CUDA hidden, refusing training")
    require(torch.cuda.device_count() == 1 and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30
            and torch.version.cuda is not None, "requires a single visible NVIDIA CUDA GPU with at least 7 GiB")
    receipt["device_name"] = torch.cuda.get_device_name(0)
    ROOT.mkdir(exist_ok=False)
    emit(ROOT / "start.json", receipt)
    torch.cuda.set_per_process_memory_fraction(min(.75, 6 * 2**30 / torch.cuda.get_device_properties(0).total_memory))
    models = {arm: train_arm(arm, train, start) for arm in ARMS}
    peak = torch.cuda.max_memory_reserved() / 2**30
    require(peak <= GATE["peak_gib"], "KILL memory")
    emit(ROOT / "freeze.json", dict(spec=SPEC, script=SCRIPT, models=models, inputs=receipt["inputs"],
                                    peak_reserved_gib=peak, torch=torch.__version__, device_name=receipt["device_name"]))
    # Each study is a separate fixed CPU replay with no other study's results as input.
    for name in LOCKS:
        remaining = GATE["seconds"] - (time.monotonic() - start)
        require(remaining > 0, "KILL time")
        result = subprocess.check_output([sys.executable, "-I", "-B", __file__, "--study", name],
                                         env=dict(os.environ, CUDA_VISIBLE_DEVICES=""), timeout=remaining)
        emit(ROOT / (name + ".json"), json.loads(result))
    results = {name: json.loads((ROOT / (name + ".json")).read_bytes())["contrasts"] for name in LOCKS}
    elapsed = time.monotonic() - start
    require(elapsed < GATE["seconds"], "KILL time")
    summary = dict(**summarize(results), seconds=elapsed, peak_reserved_gib=peak)
    emit(ROOT / "decision.json", summary)
    return summary


def main(args):
    start = time.monotonic()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    require(ROOT.parent == Path("[REDACTED_SECRET:unix_home_path]/hf-releases") and ROOT.resolve() == ROOT
            and ROOT.parent.is_dir() and os.access(ROOT.parent, os.W_OK), "unsafe staging path")
    for name, ver in CFG["packages"].items():
        require(importlib.metadata.version(name) == ver, f"package drift {name}")
    if args.study:
        return score_study(args.study)
    data, inputs = load_inputs()
    parity = dry_checks(data["train"])
    receipt = dict(config_sha256=SPEC, script_sha256=SCRIPT, inputs=inputs, study_locks=LOCKS,
                   model_source=str(Path(__file__).resolve()), base_checkpoint=None,
                   future_models={a: str(ROOT / (a + ".safetensors")) for a in ARMS},
                   parameters=M["parameters"], arms=CFG["arms"], parity=parity,
                   torch=torch.__version__, python=sys.version.split()[0])
    if args.dry_run:
        require(os.environ["CUDA_VISIBLE_DEVICES"] == "" and os.environ["HF_HUB_OFFLINE"] == "1",
                "dry run must be offline and CPU-only")
        return dict(**receipt, device="cpu", status="DRY_RUN_PASS")
    return run_stage(data["train"], receipt, start)


if __name__ == "__main__":
    print(canonical(main(args)))
