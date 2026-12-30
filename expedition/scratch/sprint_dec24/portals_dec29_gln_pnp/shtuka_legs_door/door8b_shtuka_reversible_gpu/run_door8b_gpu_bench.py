"""Door 8B single-pass benchmark. See PREREG_DOOR8B_STAGE1.md before running."""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
import traceback

START = time.perf_counter()
ROOT = Path(__file__).resolve().parent
os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
if "cuda" not in sys.argv[1:] and "--device=cuda" not in sys.argv[1:]:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, str(ROOT))

import torch
from torch import nn
from torch.nn import functional as F
import shtuka_logdet_su2_layer as layer

MAIN = "ShtukaLogDetSU2"
DENSE = "dense_residual_rmsnorm"
WRONG = "matched_op_gauge_control"
RAW = "uncalibrated_su2_no_logdet"
NULL = "scrambled_leg_null"
ARMS = (MAIN, DENSE, WRONG, RAW, NULL)
BASES = ("dense_transformer", "matched_op_sparse_mlp")
POLICIES = ("differential", "naive_freeze", "single_cosine")
SEEDS = (811, 823, 827, 829, 839)
LENGTHS = (64, 256, 1024, 4096)
TEST = (16, 64, 256, 1024)
WIDTH, ROWS, HEADS, CLASSES = 32, 32, 8, 24
NTEST = CLASSES ** 2
LIMIT = 2 * 1024**3
FILES = ("PREREG_DOOR8B_STAGE1.md", "shtuka_logdet_su2_layer.py",
         "run_door8b_gpu_bench.py", "verify_door8b_cpu_exact.py")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def seal():
    hashes = {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in FILES}
    expected = "".join(f"{value}  {name}\n" for name, value in hashes.items())
    require(expected == (ROOT/"SHA256SUMS").read_text(), "preregistration checksum mismatch")
    return hashes


def flush(path, data):
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as f:
        json.dump(data, f, allow_nan=False, indent=2, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)


def finite(*tensors):
    require(all(bool(torch.isfinite(t).all()) for t in tensors), "nonfinite tensor")


def relative(x, y):
    return (torch.linalg.vector_norm(x-y) / torch.linalg.vector_norm(y)).item()


def max_relative(x, y):
    norm = lambda z: torch.linalg.vector_norm(z, dim=(-2, -1))
    return (norm(x-y) / norm(y)).amax().item()


def cpu_rng(seed):
    return torch.Generator(device="cpu").manual_seed(seed)


def init_seed(seed):
    # All weights are initialized on host, even for the CUDA run.
    torch.random.default_generator.manual_seed(seed)


class BoardMeter:
    """One independent board sampler. Never instantiate on CPU."""
    def __init__(self):
        props = torch.cuda.get_device_properties(0)
        uuid = str(props.uuid)
        if not uuid.startswith("GPU-"):
            uuid = "GPU-" + uuid
        self.backend = "pynvml"
        self.shutdown = None
        try:
            import pynvml as nv
            nv.nvmlInit()
            self.shutdown = nv.nvmlShutdown
            handle = nv.nvmlDeviceGetHandleByUUID(uuid.encode("ascii"))

            def read():
                return (nv.nvmlDeviceGetPowerUsage(handle)/1000,
                        int(nv.nvmlDeviceGetMemoryInfo(handle).used))
            self.read = read
            read()
        except Exception:
            self.backend = "nvidia-smi"

            def query():
                cmd = ["nvidia-smi", "-i", uuid, "--query-gpu=power.draw,memory.used",
                       "--format=csv,noheader,nounits"]
                watts, mib = subprocess.check_output(cmd, text=True, timeout=3).strip().split(",")
                return float(watts), int(mib) * 1024**2
            self.read = query
        self.samples = []
        self.stop = threading.Event()
        self.error = None
        self.sample()
        self.worker = threading.Thread(target=self.loop, daemon=True)
        self.worker.start()

    def sample(self):
        w, mem = self.read()
        require(math.isfinite(w) and w > 0 and mem > 0, "invalid board sample")
        self.samples.append((time.perf_counter(), w, mem))

    def loop(self):
        try:
            while not self.stop.wait(0.025):
                self.sample()
        except Exception as exc:
            self.error = repr(exc)

    def close(self):
        self.stop.set()
        self.worker.join()
        try:
            self.sample()
        finally:
            if self.shutdown is not None:
                self.shutdown()

    def energy(self, start, end, tokens):
        require(self.error is None, "telemetry lost: " + str(self.error))
        samples = [(t, p) for t, p, _ in self.samples if start <= t <= end]
        require(len(samples) >= 2, "insufficient real board samples")
        # Trapezoids, with constant extension to window boundaries.
        samples = [(start, samples[0][1]), *samples, (end, samples[-1][1])]
        joules = sum((t1-t0)*(w0+w1)/2
                     for (t0, w0), (t1, w1) in zip(samples, samples[1:]))
        return dict(power_samples=len(samples)-2, nvml_avg_power_w=joules/(end-start),
                    energy_j_per_tok=joules/tokens, energy_tok_per_j=tokens/joules,
                    energy_wh_run=joules/3600)


class Run:
    def __init__(self, device):
        self.device = device
        self.gpu = device == "cuda"
        self.meter = None
        self.peak = 0
        self.reserved = 0
        self.train_steps = 256 if self.gpu else 12
        self.grow_steps = 160 if self.gpu else 16
        self.birth = self.grow_steps * 3 // 4

    def sync(self):
        if self.gpu:
            torch.cuda.synchronize()

    def budget(self):
        if self.gpu:
            self.peak = max(self.peak, torch.cuda.max_memory_allocated())
            self.reserved = max(self.reserved, torch.cuda.max_memory_reserved())
            require(max(self.reserved, max(s[2] for s in self.meter.samples)) < LIMIT,
                    "2 GiB ceiling reached")
            require(time.perf_counter() - START < 475, "wall budget exhausted")
            require(self.meter.error is None, "power sampler failed")

    def reset_peak(self):
        self.budget()
        if self.gpu:
            torch.cuda.reset_peak_memory_stats()

    @torch.no_grad()
    def measure(self, fn, tokens):
        self.reset_peak()
        if self.gpu:
            fn()
            self.sync()
            begin = torch.cuda.Event(enable_timing=True)
            finish = torch.cuda.Event(enable_timing=True)
            begin.record()
        start = time.perf_counter()
        repeats = 0
        while True:
            result = fn()
            self.sync()
            repeats += 1
            if not self.gpu:
                break
            if repeats >= 3 and time.perf_counter()-start >= 0.30:
                if len(self.meter.samples) >= 2 and self.meter.samples[-2][0] >= start:
                    break
                require(time.perf_counter()-start < 3, "board sampler stalled")
        if self.gpu:
            finish.record()
            finish.synchronize()
        end = time.perf_counter()
        finite(result)
        count = tokens * repeats
        row = dict(calls=repeats, tokens=count, wall_s=end-start, tok_s=count/(end-start),
                   cuda_ms=None, cuda_tok_s=None, peak_vram_bytes=None, power_samples=0,
                   nvml_avg_power_w=None, energy_j_per_tok=None, energy_tok_per_j=None,
                   energy_wh_run=None)
        if self.gpu:
            elapsed = begin.elapsed_time(finish)
            row.update(cuda_ms=elapsed, cuda_tok_s=1000*count/elapsed,
                       peak_vram_bytes=torch.cuda.max_memory_allocated())
            row.update(self.meter.energy(start, end, count))
        self.budget()
        return result, row


def orthogonal(rng, d, special=False):
    q, r = torch.linalg.qr(torch.randn(d, d, generator=rng, dtype=torch.float64))
    q *= torch.diagonal(r).sign()
    if special:
        q[:, 0] *= torch.linalg.det(q).sign()
    return q


def stress_data(run, seed, length):
    rng = cpu_rng(seed)
    d = WIDTH
    x = torch.randn(ROWS, d, generator=rng)
    a = layer.descriptor(torch.randn(d, d, generator=rng)/math.sqrt(2*d), eps=1.)
    basis = orthogonal(rng, d)
    # Unit determinant, singular values in [1/4,4], condition number 16.
    p = (orthogonal(rng, d, True) * torch.logspace(-2, 2, d, base=2,
                                                dtype=torch.float64)) @ orthogonal(rng, d, True)
    k = len(layer.schedule(length))
    q = layer.unit_quaternion(torch.randn(k, d//4, 4, generator=rng))
    tape = layer.rotor(q)
    scale = torch.tensor([1., 2., 0.5, 1.5])
    wrong = tape * (scale[None, :] / scale[:, None])
    permuted = tape[torch.randperm(k, generator=rng)]
    # Even after head permutation and conjugation, trace spectra must differ.
    def signature(gates):
        product = layer.pair_reduce(gates.double().unsqueeze(0), torch.matmul)[0]
        return product.diagonal(dim1=-2, dim2=-1).sum(-1).sort().values
    gap = (signature(tape)-signature(permuted)).abs().max().item()
    require(gap > 1e-3, "null collapsed on trace quotient")
    weights = torch.randn(length, d, d, generator=rng) * (0.15/math.sqrt(d))
    x, a, tape, wrong, permuted, weights = (
        t.to(run.device) for t in (x, a, tape, wrong, permuted, weights))
    variants = {MAIN: (a, tape), WRONG: (a.flip((0, 1)), wrong),
                RAW: (None, tape), NULL: (a, permuted), DENSE: (None, weights)}
    return x, a, variants, {"O": basis.float().to(x), "SL": p.float().to(x)}, gap


def dense_steps(x, weights, trace):
    states = [x] if trace else None
    for weight in weights.unbind(0):
        x = F.rms_norm(torch.addmm(x, x, weight), (x.shape[-1],), eps=1e-6)
        if trace:
            states.append(x)
    return torch.stack(states) if trace else x


def scalar_ops(arm, length):
    d, b = WIDTH, ROWS
    if arm == DENSE:
        return b*length*(2*d*d + 3*d + 2)
    chol = sum((d-j)*(2*j+1) for j in range(d))
    setup = chol + d**3 + b*d*(2*d-1)
    return (0 if arm == RAW else setup) + len(layer.schedule(length))*b*d*7


def compensated_product(a, b):
    """Small square FP32 probe matrices only. Retain low parts of products and sums."""
    require(a.dtype == b.dtype == torch.float32 and a.shape == b.shape == (WIDTH, WIDTH)
            and WIDTH & (WIDTH-1) == 0, "expected power-of-two probe width")

    def split(x):
        # Dekker splitting for 24-bit significands at the bounded probe scales.
        tmp = (2**12 + 1)*x
        hi = tmp - (tmp-x)
        return hi, x-hi

    x, dx = split(a.unsqueeze(2))
    y, dy = split(b.unsqueeze(0))
    high = x*y
    low = x*dy + dx*y + dx*dy
    while high.size(1) > 1:
        left, right = high[:, ::2], high[:, 1::2]
        high = left + right
        delta = high - left
        residual = (left - (high-delta)) + (right-delta)
        low = low[:, ::2] + low[:, 1::2] + residual
    return high[:, 0] + low[:, 0]


def metric_probe(x, a, p, arm, gates, length, states):
    # Reference targets are independent double solves, never fed to the model.
    # Build the same scrambled prior for all arms. Keep ordinary GEMM as a diagnostic.
    ap = compensated_product(compensated_product(p.mT, a), p)
    ap = (ap + ap.mT) / 2
    plain = p.mT @ a @ p
    plain = (plain + plain.mT) / 2
    target = torch.linalg.inv(p.double().mT @ a.double() @ p.double())
    w = layer.whitening(ap)
    q = torch.linalg.cholesky(a).mT @ p @ w
    observed = ap if arm != WRONG else ap.flip((0, 1))
    if arm in (DENSE, RAW):
        hp = torch.eye(WIDTH, device=x.device)
        observed = None
    else:
        hp = layer.logdet_metric(observed)
    if arm in (DENSE, RAW):
        h0 = torch.eye(WIDTH, device=x.device)
    else:
        h0 = layer.logdet_metric(a.flip((0, 1)) if arm == WRONG else a)
    self_error = relative(p.double() @ hp.double() @ p.double().mT, h0.double())
    plain_h = hp if observed is None else layer.logdet_metric(
        plain.flip((0, 1)) if arm == WRONG else plain)
    err = relative(hp.double(), target)
    pullback = relative(p.double() @ hp.double() @ p.double().mT, torch.linalg.inv(a.double()))
    # Compare the full word, transporting the frozen frame as well as the prior.
    if arm == DENSE:
        scrambled = dense_steps((x @ p) @ q.mT, gates, False) @ q
        path = relative(scrambled, states[-1] @ q)
    else:
        scrambled = layer.rollout(x @ p, observed, gates, length, frame=q, trace=True)
        path = max_relative(scrambled, states @ q)
    finite(hp, q, scrambled)
    return dict(metric_rel=err, pullback_rel=pullback, path_rel=path, self_rel=self_error,
                plain_metric_rel=relative(plain_h.double(), target),
                plain_max_entry=(plain_h.double()-target).abs().max().item(),
                max_entry=(hp.double()-target).abs().max().item())


@torch.no_grad()
def task1(run, rows):
    for index, seed in enumerate(SEEDS):
        for length in LENGTHS:
            x, a, variants, scrambles, gap = stress_data(run, seed, length)
            for arm in ARMS[index:] + ARMS[:index]:
                prior, gates = variants[arm]
                if arm == DENSE:
                    def fn(trace=False):
                        return dense_steps(x, gates, trace)
                else:
                    def fn(trace=False):
                        return layer.ShtukaLogDetSU2Block.rollout(
                            x, prior, gates, length, trace=trace)
                endpoint, stats = run.measure(fn, ROWS * length)
                states = fn(True)
                finite(states)
                require(torch.equal(endpoint, states[-1]), "timed path differs from audit")
                grams = states @ states.mT
                drift = max_relative(grams, grams[0])
                reverse_error = None
                if arm != DENSE:
                    back = layer.apply_legs(endpoint, gates, reverse=True)
                    reverse_error = relative(back, states[0])
                probes = {name: metric_probe(x, a, p, arm, gates, length, states)
                          for name, p in scrambles.items()}
                rows.append(dict(seed=seed, L=length, arm=arm, gram_drift=drift,
                                 active=len(gates), flops=scalar_ops(arm, length),
                                 reverse_rel=reverse_error, equivariance=probes,
                                 null_trace_gap=gap, **stats))
                del states, grams
                run.budget()
        print(f"Task 1 seed {seed} complete", flush=True)


class Words:
    """Binary tetrahedral group. Labels come from a separate Hamilton table."""
    def __init__(self):
        self.atoms = torch.cat((torch.eye(4), -torch.eye(4),
                                torch.tensor(list(itertools.product((-0.5, 0.5), repeat=4)))))
        a, b = self.atoms[:, None], self.atoms[None, :]
        u, v = a[..., 1:], b[..., 1:]
        scalar = a[..., :1]*b[..., :1] - (u*v).sum(-1, keepdim=True)
        vector = a[..., :1]*v + b[..., :1]*u + torch.linalg.cross(u, v)
        words = torch.cat((scalar, vector), dim=-1)
        self.table = (words @ self.atoms.T).argmax(-1)
        self.complete = self.table.argsort(dim=1)
        require(torch.equal(self.atoms[self.table], words), "group closure")
        require(bool((self.table != self.table.T).any()), "group must be non-Abelian")
        require(bool((self.table.sort(1).values == torch.arange(CLASSES)).all()), "Latin rows")

    def product(self, ids):
        return layer.pair_reduce(ids, lambda a, b: self.table[a, b])

    def train(self, seed, steps, device):
        ids = torch.randint(CLASSES, (steps*64, 16), generator=cpu_rng(seed))
        y = self.product(ids).view(steps, 64)
        return self.atoms[ids].view(steps, 64, 16, 4).to(device), y.to(device)

    def test(self, seed, length, device):
        # Each pair (true product, independent replacement product) appears once.
        rng = cpu_rng(seed)
        order = torch.randperm(NTEST, generator=rng)
        labels, other = order // CLASSES, order % CLASSES

        def conditional(target):
            prefix = torch.randint(CLASSES, (NTEST, length-1), generator=rng)
            last = self.complete[self.product(prefix), target]
            ids = torch.cat((prefix, last[:, None]), dim=1)
            require(torch.equal(self.product(ids), target), "incorrect test labels")
            return self.atoms[ids].to(device)
        return conditional(labels), conditional(other), labels.to(device)


class SparseMLPBank(layer.HeadBank):
    """Same leaves and leg tree. Two local affine layers replace each product."""
    def __init__(self):
        super().__init__(HEADS, CLASSES)
        self.up = nn.Parameter(torch.randn(HEADS, 8, 4) / math.sqrt(8))
        self.down = nn.Parameter(torch.randn(HEADS, 4, 4) / 2)
        self.b1 = nn.Parameter(torch.zeros(HEADS, 4))
        self.b2 = nn.Parameter(torch.zeros(HEADS, 4))

    def merge(self, left, right):
        x = torch.cat((left, right), -1)
        h = F.relu(torch.einsum("blhi,hij->blhj", x, self.up) + self.b1)
        z = left + (torch.einsum("blhi,hij->blhj", h, self.down) + self.b2)
        return F.normalize(z, dim=-1)

    def features(self, tokens):
        return layer.pair_reduce(self.actions(tokens), self.merge)


class SparseMLP(nn.Module):
    def __init__(self):
        super().__init__()
        self.bank = SparseMLPBank()
        self.bias = nn.Parameter(torch.zeros(CLASSES))

    def forward(self, x):
        return self.bank(x) + self.bias


class Transformer(nn.Module):
    """Single causal pre-norm block. RMSNorm stays inside this baseline."""
    def __init__(self):
        super().__init__()
        self.embed = nn.Linear(4, 8, bias=False)
        self.norm1 = nn.RMSNorm(8, eps=1e-6)
        self.qkv = nn.Linear(8, 24, bias=False)
        self.out = nn.Linear(8, 8, bias=False)
        self.norm2 = nn.RMSNorm(8, eps=1e-6)
        self.mlp = nn.Sequential(nn.Linear(8, 25, bias=False), nn.GELU(),
                                 nn.Linear(25, 8, bias=False))
        self.read = nn.Linear(8, CLASSES)
        theta = torch.arange(1024)[:, None] * torch.tensor([1., 0.01])
        self.register_buffer("cos", theta.cos())
        self.register_buffer("sin", theta.sin())

    def rotate(self, x):
        a, b = x[..., ::2], x[..., 1::2]
        c, s = self.cos[:x.size(2)], self.sin[:x.size(2)]
        return torch.stack((a*c-b*s, a*s+b*c), -1).flatten(-2)

    def forward(self, tokens):
        x = self.embed(tokens)
        q, k, v = self.qkv(self.norm1(x)).view(*x.shape[:2], 3, 2, 4).permute(2, 0, 3, 1, 4)
        att = F.scaled_dot_product_attention(self.rotate(q), self.rotate(k), v, is_causal=True)
        x = x + self.out(att.transpose(1, 2).flatten(2))
        x = x + self.mlp(self.norm2(x))
        return self.read(x[:, -1])


FACTORIES = {MAIN: lambda: layer.ShtukaLogDetSU2Block(HEADS),
             BASES[0]: Transformer, BASES[1]: SparseMLP}


def parameters(model):
    return sum(p.numel() for p in model.parameters() if p.requires_grad)


def optimize(model, opt, x, y):
    opt.zero_grad(set_to_none=True)
    logits = model(x)
    loss = F.cross_entropy(logits, y)
    loss.backward()
    live = [p for p in model.parameters() if p.requires_grad]
    require(all(p.grad is not None for p in live), "disconnected parameter")
    # Keep the original and newborn updates isolated even when clipping activates.
    norms = [nn.utils.clip_grad_norm_(active, 1., error_if_nonfinite=True)
             for group in opt.param_groups
             if (active := [p for p in group["params"] if p.requires_grad])]
    norm = torch.stack(norms).norm()
    finite(loss, logits, norm)
    opt.step()
    return loss.detach().item(), norm.item()


@torch.no_grad()
def predict(model, x):
    return torch.cat([model(batch) for batch in x.split(12)])


def task2(run, words, rows):
    for seed in SEEDS[:3]:
        train_x, train_y = words.train(seed + 10000, run.train_steps, run.device)
        tests = {n: words.test(seed + 20000 + 10*n, n, run.device) for n in TEST}
        for name, make in FACTORIES.items():
            run.reset_peak()
            init_seed(seed)
            model = make().to(run.device)
            nparams = parameters(model)
            require(nparams == (1368 if name == BASES[1] else 920), "parameter mismatch")
            opt = torch.optim.AdamW(model.parameters(), lr=0.01, weight_decay=0.)
            losses, norms = [], []
            run.sync()
            train_start = time.perf_counter()
            for step in range(run.train_steps):
                layer.ShtukaLogDetSU2Block.set_birth_lr(opt, step, run.train_steps, 0, .01, False)
                loss, norm = optimize(model, opt, train_x[step], train_y[step])
                losses.append(loss)
                norms.append(norm)
                if step % 32 == 0:
                    run.budget()
            run.sync()
            train_tok_s = 64*16*run.train_steps/(time.perf_counter()-train_start)
            finite(*model.parameters())
            train_peak = torch.cuda.max_memory_allocated() if run.gpu else None
            model.eval()
            for n, (x, shuffled, y) in tests.items():
                logits, stats = run.measure(lambda: predict(model, x), NTEST*n)
                alternate = predict(model, shuffled)
                finite(alternate)
                correct = int((logits.argmax(1) == y).sum())
                null = int((alternate.argmax(1) == y).sum())
                rows.append(dict(seed=seed, arm=name, L=n, params=nparams,
                                 train_loss_first=losses[0], train_loss_last=losses[-1],
                                 grad_max=max(norms), train_peak_vram_bytes=train_peak,
                                 train_tok_s=train_tok_s,
                                 accuracy=correct/NTEST, null_accuracy=null/NTEST,
                                 correct=correct, null_correct=null, examples=NTEST, **stats))
            print(f"Task 2 seed {seed} {name} complete", flush=True)
            del opt, model
        del tests


def task3(run, words, rows):
    for seed in SEEDS[:3]:
        x, y = words.train(seed + 30000, run.grow_steps, run.device)
        test, _, target = words.test(seed + 40000, 16, run.device)
        for policy in POLICIES:
            init_seed(seed + 50000)
            model = layer.ShtukaLogDetSU2Block(4).to(run.device)
            opt = torch.optim.AdamW(model.parameters(), lr=.01, weight_decay=0.)
            row = dict(seed=seed, policy=policy)
            for step in range(run.grow_steps):
                if step == run.birth:
                    with torch.no_grad():
                        before = model(x[step])
                        base_loss = F.cross_entropy(before, y[step])
                        row["pre_test_loss"] = F.cross_entropy(predict(model, test), target).item()
                        if policy == "naive_freeze":
                            model.requires_grad_(False)
                        new = model.expand_width_zero_shock(8)
                        after = model(x[step])
                        row.update(shock=abs((F.cross_entropy(after, y[step])-base_loss).item()),
                                   max_logit_change=(after-before).abs().max().item(),
                                   new_feature_rms=new.features(x[step]).square().mean().sqrt().item())
                        require(model.heads == 8, "birth failed")
                    opt.add_param_group({"params": list(new.parameters()), "born": True})
                model.set_birth_lr(opt, step, run.grow_steps, run.birth, .01,
                                   policy == "differential")
                optimize(model, opt, x[step], y[step])
                if step in (run.birth, run.birth+1):
                    offset = step-run.birth+1
                    row[f"incoming_grad_{offset}"] = new.incoming.grad.norm().item()
                    row[f"outgoing_grad_{offset}"] = new.outgoing.weight.grad.norm().item()
                    row[f"min_head_grad_{offset}"] = new.outgoing.weight.grad.reshape(
                        CLASSES, 4, 4).norm(dim=(0, 2)).min().item()
                    if step == run.birth:
                        row.update(old_lr=opt.param_groups[0]["lr"], new_lr=opt.param_groups[1]["lr"])
                if step % 32 == 0:
                    run.budget()
            finite(*model.parameters())
            logits = predict(model, test)
            finite(logits)
            row.update(test_loss=F.cross_entropy(logits, target).item(),
                       test_accuracy=(logits.argmax(1) == target).float().mean().item(),
                       new_readout_norm=new.outgoing.weight.detach().norm().item())
            rows.append(row)
            print(f"Task 3 seed {seed} {policy} complete", flush=True)


def cpu_units():
    """Small independent autograd, orientation and isolation checks."""
    init_seed(808)
    dtype = torch.float64
    factor = torch.randn(4, 4, dtype=dtype, requires_grad=True)
    metric = lambda v: layer.logdet_metric(layer.descriptor(v, eps=1.))
    require(torch.autograd.gradcheck(metric, (factor,)), "metric backward")
    model = layer.ShtukaLogDetSU2Block(1, 3).double()
    tokens = torch.randn(2, 5, 4, dtype=dtype, requires_grad=True)
    names, params = zip(*model.named_parameters())

    def call(x, *weights):
        return torch.func.functional_call(model, dict(zip(names, weights)), (x,))
    require(torch.autograd.gradcheck(call, (tokens, *params), fast_mode=True),
            "whole-block backward")
    with torch.no_grad():
        old = model(tokens)
        bank = model.expand_width_zero_shock(3)
        bank.incoming.mul_(3)
        require(torch.equal(old, model(tokens)), "incoming leak before birth")
        group = Words()
        matrices = layer.rotor(group.atoms)
        values = layer.relative_transport(group.atoms[:, None, :],
                                          torch.eye(4), matrices[None])
        require(torch.equal(values, group.atoms[group.table]), "all 576 products")
        x = torch.randn(5, 8, dtype=dtype)
        gates = layer.rotor(layer.unit_quaternion(torch.randn(3, 2, 4, dtype=dtype)))
        trace = layer.rollout(x, None, gates, 12, (1, 3, 12), trace=True)
        require(relative(layer.apply_legs(trace[-1], gates, reverse=True), x) < 1e-12,
                "adjoint round trip")
        require(max_relative(trace @ trace.mT, x @ x.T) < 1e-12, "prefix Gram")
        for bad in ((0, 3, 12), (1, 3, 3), (4, 3, 12), (1, 2, 13), (1, 2)):
            try:
                layer.rollout(x, None, gates, 12, bad)
            except ValueError:
                continue
            raise RuntimeError("invalid schedule accepted")
    return "PASS metric + block gradcheck, isolation, 576 products, schedule, Gram, reversal"


def grid(rows, names, *axes):
    keys = [tuple(r[n] for n in names) for r in rows]
    require(len(keys) == len(set(keys)) and set(keys) == set(itertools.product(*axes)),
            "duplicate, unexpected or missing record")
    return dict(zip(keys, rows))


def evaluate(data):
    """Fail closed. Require complete grids before making any comparison."""
    json.dumps(data, allow_nan=False)
    gpu = data["device"] == "cuda"
    stress = grid(data["task1"], ("seed", "L", "arm"), SEEDS, LENGTHS, ARMS)
    learn = grid(data["task2"], ("seed", "L", "arm"), SEEDS[:3], TEST, tuple(FACTORIES))
    birth = grid(data["task3"], ("seed", "policy"), SEEDS[:3], POLICIES)
    for row in itertools.chain(stress.values(), learn.values()):
        require(row["wall_s"] > 0 and row["tok_s"] > 0 and row["calls"] >= 1, "bad timing")
        if gpu:
            require(row["power_samples"] >= 2 and all(row[k] > 0 for k in (
                "cuda_ms", "cuda_tok_s", "peak_vram_bytes", "nvml_avg_power_w",
                "energy_j_per_tok", "energy_tok_per_j", "energy_wh_run")), "missing GPU data")
    checks = {f"KG-{i}": [] for i in range(1, 6)}
    for seed in SEEDS:
        win = stress[seed, 1024, MAIN]
        control = stress[seed, 1024, WRONG]
        dense = stress[seed, 1024, DENSE]
        g, c = win["gram_drift"], control["gram_drift"]
        require(win["flops"] == control["flops"], "unmatched operations")
        checks["KG-1"].append(dict(seed=seed, drift=g, control=c,
                                   ok=0 <= g < 1e-4 and c > 0 and 100*g <= c))
        for n, kind in itertools.product(LENGTHS, ("O", "SL")):
            err = stress[seed, n, MAIN]["equivariance"][kind]
            raw = stress[seed, n, RAW]["equivariance"][kind]
            good = (all(0 <= err[k] < 1e-4 for k in ("metric_rel", "pullback_rel", "path_rel", "self_rel"))
                    and raw["metric_rel"] > 0 and 100*err["metric_rel"] <= raw["metric_rel"]
                    and 0 <= err["plain_metric_rel"] < 1e-4
                    and 100*err["plain_metric_rel"] <= raw["plain_metric_rel"])
            checks["KG-2"].append(dict(seed=seed, L=n, basis=kind, ok=good,
                                       metric=err["metric_rel"], raw=raw["metric_rel"]))
        ops = dense["flops"]/win["flops"]
        wall = win["tok_s"]/dense["tok_s"] if gpu else None
        events = win["cuda_tok_s"]/dense["cuda_tok_s"] if gpu else None
        checks["KG-3"].append(dict(seed=seed, flops_ratio=ops, wall_ratio=wall,
                                   cuda_ratio=events, ok=gpu and ops >= 2 and min(wall, events) > 1.15))
    for seed in SEEDS[:3]:
        for n in (256, 1024):
            winner = learn[seed, n, MAIN]
            controls = [learn[seed, n, m]["correct"] for m in BASES]
            hits = winner["correct"]
            null = winner["null_correct"]
            checks["KG-4"].append(dict(seed=seed, L=n, hits=hits, controls=controls,
                                       null_hits=null, ok=hits > max(controls + [NTEST//CLASSES])
                                       and null*CLASSES == NTEST))
        for policy in POLICIES:
            row = birth[seed, policy]
            good = (0 <= row["shock"] < 1e-5 and row["max_logit_change"] < 1e-5
                    and row["min_head_grad_1"] > 0 and row["incoming_grad_1"] == 0
                    and row["incoming_grad_2"] > 0 and row["new_feature_rms"] > 0)
            checks["KG-5"].append(dict(seed=seed, policy=policy, ok=good))
    statuses = {key: "PASS" if all(r["ok"] for r in parts) else "KILL"
                for key, parts in checks.items()}
    if not gpu:
        statuses["KG-3"] = "UNMEASURED_CPU"
    wins = {other: sum(birth[s, "differential"]["test_loss"] < birth[s, other]["test_loss"]
                       for s in SEEDS[:3]) for other in POLICIES[1:]}
    resources = data["resources"]
    if gpu:
        require(0 < resources["wall_s"] < 480 and all(0 < resources[k] < LIMIT for k in (
            "peak_allocated_bytes", "peak_reserved_bytes", "peak_sampled_board_bytes"))
            and resources["energy_wh_run"] > 0, "resource check failed")
    passed = gpu and all(value == "PASS" for value in statuses.values())
    data.update(gates=statuses, comparisons=checks, differential_loss_wins=wins,
                trap5_supported=gpu and all(x == 3 for x in wins.values()),
                stage1_pass=passed,
                verdict=("PASS" if passed else "KILL") if gpu else "CPU_SMOKE_ONLY")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", required=True, choices=("cpu", "cuda"))
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if args.smoke != (args.device == "cpu"):
        parser.error("use --device cpu --smoke OR --device cuda")
    run = Run(args.device)
    dest = ROOT / ("gpu" if run.gpu else ".") / "STAGE1_VERDICT.json"
    dest.parent.mkdir(exist_ok=True)
    data = dict(device=args.device, torch=str(torch.__version__), smoke=args.smoke,
                stage1_pass=False, verdict="INCOMPLETE", task1=[], task2=[], task3=[],
                train_steps=run.train_steps, growth_steps=run.grow_steps, birth=run.birth)
    flush(dest, data)
    try:
        data["sha256"] = seal()
        torch.set_num_threads(1)
        torch.use_deterministic_algorithms(True)
        torch.set_float32_matmul_precision("highest")
        if run.gpu:
            require(torch.cuda.is_available(), "CUDA required")
            data["gpu"] = torch.cuda.get_device_name(0)
            require("3080" in data["gpu"], "requires RTX 3080")
            run.meter = BoardMeter()
        else:
            require(os.environ["CUDA_VISIBLE_DEVICES"] == "", "CPU only")
            data["cpu_units"] = cpu_units()
            print(data["cpu_units"], flush=True)
        try:
            task1(run, data["task1"])
            flush(dest, data)
            words = Words()
            task2(run, words, data["task2"])
            flush(dest, data)
            task3(run, words, data["task3"])
            run.sync()
            run.budget()
        finally:
            if run.meter is not None:
                run.meter.close()
        resources = dict(peak_allocated_bytes=None, peak_reserved_bytes=None,
                         peak_sampled_board_bytes=None, energy_wh_run=None)
        if run.gpu:
            meter = run.meter
            usage = meter.energy(meter.samples[0][0], meter.samples[-1][0], 1)
            resources.update(peak_allocated_bytes=run.peak, peak_reserved_bytes=run.reserved,
                             peak_sampled_board_bytes=max(s[2] for s in meter.samples),
                             power_source=meter.backend, energy_wh_run=usage["energy_wh_run"],
                             power_samples=usage["power_samples"],
                             nvml_avg_power_w=usage["nvml_avg_power_w"])
        require(seal() == data["sha256"], "files changed during execution")
        resources["wall_s"] = time.perf_counter()-START
        data["resources"] = resources
        evaluate(data)
        flush(dest, data)
        print("Task 4", data["gates"], data["verdict"], flush=True)
        return int(run.gpu and not data["stage1_pass"])
    except BaseException as exc:
        failure = dict(device=args.device, verdict="ERROR", stage1_pass=False,
                       error=repr(exc), counts=[len(data[k]) for k in ("task1", "task2", "task3")])
        flush(dest, failure)
        traceback.print_exc()
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
