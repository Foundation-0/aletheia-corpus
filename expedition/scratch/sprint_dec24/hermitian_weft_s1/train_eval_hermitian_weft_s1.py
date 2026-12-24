"""Track C Stage 1. All inputs are local. A negative scientific result exits normally."""
import argparse
from collections import Counter
from contextlib import nullcontext
from fractions import Fraction
import gc
import hashlib
import io
import json
import math
import os
from pathlib import Path
import random
import sys
import threading
import time

os.environ["HF_HUB_OFFLINE"] = "1"
import torch
import torch.nn.functional as F
from torch.utils._python_dispatch import TorchDispatchMode

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import hermitian_weft_model as model
from build_manifest_c import generate_binding_draw

ARMS = ("candidate", "static_haar", "additive_memory", "flat_sliding8")
PINS = {
    "manifest_c.json": "4f56cc2662272b44f856389b196521a91f12016e421bbb581aeb284152d23926",
    "wiki.train.raw": "9e9fa1ad55b1c2c95b08e37dd8e653f638fac2c6de904b79e813611eefbc985f",
    "hermitian_weft_model.py": "578381d99fde8f16743790ed23dc5df3ceda0504fd0f0e093acc9b951c074008",
    "build_manifest_c.py": "131c6524735243787bc5c49d332925a84c7b128305f86714b191b192a617d923",
}
LIMIT = 7680 * 2**20
START = time.monotonic()


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n")


def inputs(args):
    raw, wiki = args.manifest.read_bytes(), args.wiki.read_bytes()
    hashes = {"manifest_c.json": digest(raw), "wiki.train.raw": digest(wiki)}
    for name in ("hermitian_weft_model.py", "build_manifest_c.py"):
        hashes[name] = digest((ROOT / name).read_bytes())
    check(hashes == PINS, "input seal mismatch")
    check(args.manifest.with_suffix(".sha256").read_text().split() ==
          [hashes["manifest_c.json"], "manifest_c.json"], "manifest sidecar")
    for name in ("train_eval_hermitian_weft_s1.py", "cloud_run_c.sh", "manifest_c.sha256"):
        hashes[name] = digest((ROOT / name if name != "manifest_c.sha256" else
                               args.manifest.with_suffix(".sha256")).read_bytes())
    data = json.loads(raw)
    check(data["train_seed"] == 328 and data["binding_eval"]["seed"] == 329, "seed")
    docs = [bytes.fromhex(r["bytes_hex"]) for r in data["c4"]["docs_c"]]
    draws = [bytes.fromhex(r["bytes_hex"]) for r in data["binding_eval"]["draws"]]
    check(len(docs) == len(draws) == 600 and all(len(x) == 2049 for x in docs)
          and all(len(x) == 2048 for x in draws), "eval dimensions")
    return hashes, wiki, docs, draws


class Guard:
    """A dedicated 20 Hz thread polls clocks and the driver Xid event queue."""
    def __init__(self, gpu, out):
        self.gpu, self.out = gpu, out
        self.stop = threading.Event()
        self.cooling = False
        self.stats = dict(samples=0, target_hz=20 if gpu else 0, max_temp_c=0,
                          max_gap_s=0, throttle_or=0, xids=[], faults=[], pauses=0,
                          peak_device_bytes=0, elapsed_s=0)
        self.last = None

    def sample(self):
        nv, h, s = self.nv, self.handle, self.stats
        now = time.monotonic()
        temp = nv.nvmlDeviceGetTemperature(h, nv.NVML_TEMPERATURE_GPU)
        try:
            mask = self.clocks(h)
        except nv.NVMLError_FunctionNotFound:
            self.clocks = nv.nvmlDeviceGetCurrentClocksThrottleReasons
            mask = self.clocks(h)
        used = nv.nvmlDeviceGetMemoryInfo(h).used
        s["samples"] += 1
        s["max_temp_c"] = max(s["max_temp_c"], temp)
        s["peak_device_bytes"] = max(s["peak_device_bytes"], used)
        s["throttle_or"] |= mask
        s["max_gap_s"] = max(s["max_gap_s"], now - (self.last or now))
        self.last = now
        s["elapsed_s"] = now - self.t0
        check(now - START < 2390, "timeout")
        check(not mask & 0xc8, f"throttle {mask:#x}")
        check(used <= LIMIT, "device VRAM exceeded")
        try:
            event = nv.nvmlEventSetWait(self.events, 0)
        except nv.NVMLError as exc:
            if exc.value != nv.NVML_ERROR_TIMEOUT:
                raise
        else:
            s["xids"].append(int(event.eventData))
            raise RuntimeError(f"Xid {event.eventData}")
        if temp >= 78 and not self.cooling:
            self.cooling = True
            s["pauses"] += 1
        if temp <= 75:
            self.cooling = False

    def monitor(self):
        tick = self.t0
        try:
            while True:
                tick += .05
                if self.stop.wait(max(0, tick - time.monotonic())):
                    break
                self.sample()
        except Exception as exc:
            self.stats["faults"].append(str(exc))
            print("NVML STOP", self.stats, flush=True)
            try:
                write_json(self.out / "nvml_failure.json", self.stats)
            finally:
                os._exit(2)

    def __enter__(self):
        if self.gpu:
            import pynvml as nv
            self.nv = nv
            nv.nvmlInit()
            h = self.handle = nv.nvmlDeviceGetHandleByIndex(0)
            check("L40S" in str(nv.nvmlDeviceGetName(h)), "wrong GPU")
            check(nv.nvmlDeviceGetUtilizationRates(h).gpu == 0 and
                  not nv.nvmlDeviceGetComputeRunningProcesses(h), "GPU busy")
            check(os.sysconf("SC_AVPHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") >= 12 * 2**30
                  or int(Path("/proc/meminfo").read_text().split("MemAvailable:")[1].split()[0])
                  >= 12 * 2**20, "host RAM")
            self.clocks = getattr(nv, "nvmlDeviceGetCurrentClocksEventReasons", None)
            if not self.clocks:
                self.clocks = nv.nvmlDeviceGetCurrentClocksThrottleReasons
            self.events = nv.nvmlEventSetCreate()
            nv.nvmlDeviceRegisterEvents(h, nv.nvmlEventTypeXidCriticalError, self.events)
            self.t0 = time.monotonic()
            self.sample()
            check(self.stats["max_temp_c"] <= 60, "hot start")
            self.worker = threading.Thread(target=self.monitor, daemon=True)
            self.worker.start()
            check(torch.cuda.device_count() == 1 and torch.cuda.is_bf16_supported(), "CUDA/BF16")
        return self

    def wait(self):
        while self.cooling:
            time.sleep(.05)

    def __exit__(self, *exc):
        if self.gpu:
            self.stop.set()
            self.worker.join()
            self.sample()
            self.nv.nvmlEventSetFree(self.events)
            self.nv.nvmlShutdown()


class MatrixCount(TorchDispatchMode):
    """Instrument the actual first forward + backward of the fixed-shape graph.
    Count 2 FLOPs per MAC, dense masked SDPA (including fused backward QK
    recomputation), and unit triangular solves. Excludes scalar ops and optimizer.
    """
    def __init__(self):
        super().__init__()
        self.ops = Counter()

    def __torch_dispatch__(self, func, types, args=(), kwargs=None):
        name = func._schema.name.split("::")[-1]
        if name in ("mm", "bmm", "addmm", "baddbmm"):
            a, b = args[:2] if name in ("mm", "bmm") else args[1:3]
            self.ops[name] += 2 * a.numel() * b.size(-1)
        elif name == "linalg_solve_triangular":
            self.ops[name] += args[1].numel() * (args[0].size(-1) - 1)
        elif name.startswith("_scaled_dot_product_") and "attention" in name:
            backward = "backward" in name
            q, k = args[1:3] if backward else args[:2]
            self.ops[name] += (10 if backward else 4) * q.numel() * k.size(-2)
        return func(*args, **(kwargs or {}))


def analytical(d, arm):
    # Per update, matrix FLOPs for the supplied implementation (fused SDPA).
    flat = arm == ARMS[-1]
    linear = 6 * 4096 * (96 * d * d + d * 256)
    attention = (8 if flat else 4) * 14 * 4096 * 512 * d
    if flat:
        return linear + attention
    haar = 1024 * d * (64 + (0 if arm == "static_haar" else 36))
    # Per head, per middle block. KK, QK, KS, QS, masked QK @ U, U^T K.
    # First state is constant and last update has no backward consumers.
    c, f, v = 32, 32, 64
    state_matmul = 2 * c * f * v
    wy = 3 * (4 * c*c*f + 3 * state_matmul + 2 * c*c*v)
    solves = 2 * c * (c-1) * v + 2 * c*c*v
    memory = 8 * 8 * (d//64) * (8 * (wy + solves) - 4 * state_matmul)
    return linear + attention + haar + memory


def make(arm, d, device):
    torch.manual_seed(328)
    return model.HermitianWeftModel(d=d, mode=arm, use_chunked=True).to(device)


@torch.no_grad()
def causality(net, guard, phase):
    net.float().eval()
    x = torch.randint(256, (1, 512), generator=torch.Generator().manual_seed(328)).to(
        net.embed.weight.device)
    base = net(x)
    check(base.dtype == torch.float32 and torch.isfinite(base).all().item(), "FP32 reference")
    result = {}
    for cut in (508, 509, 510, 511, 8, 9, 10, 11):
        guard.wait()
        changed = x.clone()
        changed[:, cut:] = (changed[:, cut:] + 73) % 256
        trial = net(changed)
        diff = (base[:, :cut] - trial[:, :cut]).abs().max().item()
        same = torch.equal(base[:, :cut].argmax(-1), trial[:, :cut].argmax(-1))
        result[str(cut)] = dict(diff=diff, same_argmax=same)
        check(torch.isfinite(trial).all().item() and same and diff <= 1e-5,
              f"{phase} leak cut={cut} diff={diff} argmax={same}")
    print(phase, "causality", result, flush=True)
    return result


@torch.no_grad()
def parity(device):
    torch.manual_seed(3280)
    q, k = (F.normalize(torch.randn(2, 8, 256, 32, device=device), dim=-1) for _ in range(2))
    v = torch.randn(2, 8, 256, 64, device=device)
    diff = (model.delta_memory_chunked(q, k, v) -
            model.delta_memory_sequential(q, k, v)).abs().max().item()
    print("chunk_seq_diff", diff, flush=True)
    check(diff <= 1e-5, "delta parity")
    return diff


def mixed(net):
    # No general autocast. It would downcast matmuls inside the FP32 delta scan.
    for layer in net.modules():
        if isinstance(layer, model.RMSNorm):
            layer.register_forward_pre_hook(lambda m, args: (args[0].float(),))
            layer.register_forward_hook(lambda m, args, out: out.bfloat16())


def forward(net, x, gpu):
    if not gpu:
        return net(x)
    params = {name: p.bfloat16() if p.ndim == 2 else p for name, p in net.named_parameters()}
    return torch.func.functional_call(net, params, x)


def batch(rng, wiki, seen, stream, device):
    starts = [rng.randrange(len(wiki) - 511) for _ in range(6)]
    rows = [wiki[s:s+512] for s in starts]
    for _ in range(2):
        seq = generate_binding_draw(rng, length=512)[0]
        sha = digest(seq)
        check(sha not in seen, "binding overlap")
        seen.add(sha)
        rows.append(seq)
    data = b"".join(rows)
    stream.update(data)
    return torch.frombuffer(bytearray(data), dtype=torch.uint8).reshape(8, 512).to(device, torch.long)


def sync(gpu):
    if gpu:
        torch.cuda.synchronize()


def train(arm, cfg, wiki, excluded, guard, out, device):
    gpu, steps, d = guard.gpu, cfg["updates"], cfg["d"]
    if gpu:
        torch.cuda.reset_peak_memory_stats()
    net = make(arm, d, device)
    if gpu:
        mixed(net)
    opt = torch.optim.AdamW(net.parameters(), lr=5e-4, betas=(.9, .95), weight_decay=.1, fused=gpu)
    rng, seen, stream = random.Random(328), set(excluded), hashlib.sha256()
    counter = MatrixCount()
    warm = cfg["warmup"]
    sync(gpu)
    start = time.monotonic()
    for i in range(1, steps + 1):
        guard.wait()
        factor = i / warm if i <= warm else .55 + .45 * math.cos(math.pi * (i-warm)/(steps-warm))
        opt.param_groups[0]["lr"] = 5e-4 * factor
        x = batch(rng, wiki, seen, stream, device)
        opt.zero_grad(set_to_none=True)
        with counter if i == 1 else nullcontext():
            logits = forward(net, x, gpu).float()
            loss = F.cross_entropy(logits[:, :-1].reshape(-1, 256), x[:, 1:].reshape(-1))
            loss = loss + F.cross_entropy(logits[6:, -2], x[6:, -1])
            check(torch.isfinite(loss).item() and torch.isfinite(logits).all().item(), "NaN/Inf")
            loss.backward()
        torch.nn.utils.clip_grad_norm_(net.parameters(), 1., error_if_nonfinite=True)
        opt.step()
        if i in (1, steps) or i % 100 == 0:
            sync(gpu)
            elapsed = time.monotonic() - start
            print(arm, i, "loss", loss.item(), "seconds", round(elapsed, 3), flush=True)
            if i == 100:
                left = (steps - i) + (3 - ARMS.index(arm)) * steps
                # Four eval passes, 1200 sequences each. Budget a third of
                # the training step per equivalent forward-only byte count.
                estimate = elapsed / i * (left + 4 * 1200 * 2048 / (3 * 4096))
                check(time.monotonic() - START + estimate < 2390, "100-update time projection")
        if gpu:
            check(torch.cuda.max_memory_allocated() <= LIMIT, "peak VRAM")
    sync(gpu)
    seconds = time.monotonic() - start
    state = {k: v.cpu() for k, v in net.state_dict().items()}
    check(all(torch.isfinite(v).all().item() for v in state.values()), "nonfinite weights")
    buf = io.BytesIO()
    torch.save(dict(arm=arm, config=cfg, state=state), buf)
    payload = buf.getvalue()
    (out / (arm + ".pt")).write_bytes(payload)
    metrics = dict(params=sum(p.numel() for p in net.parameters()), train_wall_s=seconds,
                   train_sha256=stream.hexdigest(), checkpoint_sha256=digest(payload),
                   final_loss=loss.item(), train_peak_bytes=torch.cuda.max_memory_allocated() if gpu else 0,
                   analytical_flops=steps * analytical(d, arm), measured_ops_per_update=dict(counter.ops),
                   measured_flops=steps * sum(counter.ops.values()))
    write_json(out / (arm + "_train.json"), metrics)
    print(arm, metrics, flush=True)
    return metrics


@torch.no_grad()
def evaluate(arm, cfg, stats, docs, draws, guard, out, device):
    gpu = guard.gpu
    if gpu:
        torch.cuda.reset_peak_memory_stats()
    payload = (out / (arm + ".pt")).read_bytes()
    check(digest(payload) == stats["checkpoint_sha256"], "checkpoint readback")
    saved = torch.load(io.BytesIO(payload), map_location="cpu", weights_only=True)
    check(saved["arm"] == arm and saved["config"] == cfg, "wrong checkpoint")
    net = make(arm, cfg["d"], device).eval()
    net.load_state_dict(saved["state"])
    if gpu:
        mixed(net)
    start = time.monotonic()
    bpb, correct = [], []
    size = 8 if gpu else 2
    for rows, binding in ((docs, False), (draws, True)):
        for offset in range(0, len(rows), size):
            guard.wait()
            part = rows[offset:offset+size]
            batch_bytes = bytearray(b"".join(part))
            ids = torch.frombuffer(batch_bytes, dtype=torch.uint8).view(len(part), -1).to(device, torch.long)
            # Never feed the answer. Pad the last position for the four-byte frames.
            x = F.pad(ids[:, :-1], (0, 1)) if binding else ids[:, :-1].contiguous()
            y = forward(net, x, gpu).float()
            check(torch.isfinite(y).all().item(), "nonfinite eval")
            if binding:
                correct.extend((y[:, -2].argmax(-1) == ids[:, -1]).int().tolist())
            else:
                nll = F.cross_entropy(y.flatten(0, 1), ids[:, 1:].reshape(-1), reduction="none")
                bpb.extend((nll.view(len(part), 2048).double().mean(1) / math.log(2)).tolist())
            if gpu:
                check(torch.cuda.max_memory_allocated() <= LIMIT, "eval VRAM")
    stats.update(bpb=bpb, binding=correct, mean_bpb=math.fsum(bpb)/len(bpb),
                 accuracy=sum(correct)/len(correct), eval_wall_s=time.monotonic()-start,
                 eval_peak_bytes=torch.cuda.max_memory_allocated() if gpu else 0)
    write_json(out / (arm + "_metrics.json"), stats)
    print(arm, "BPB", stats["mean_bpb"], "binding", sum(correct), len(correct), flush=True)


def post_check(cfg, stats, guard, out, device):
    payload = (out / "candidate.pt").read_bytes()
    check(digest(payload) == stats["checkpoint_sha256"], "post checkpoint")
    net = make("candidate", cfg["d"], device)
    net.load_state_dict(torch.load(io.BytesIO(payload), map_location="cpu", weights_only=True)["state"])
    return causality(net, guard, "post")


def compare(arms):
    cand, haar, add, flat = (arms[key] for key in ARMS)
    tests, family = {}, {name: Fraction(1) for name in ("A1", "A2", "B1", "B2")}
    for name, ref, direction in (("bpb", haar, -1), ("binding", add, 1)):
        differences = [(x-y)*direction for x, y in zip(cand[name], ref[name])]
        w = sum(x > 0 for x in differences)
        l = sum(x < 0 for x in differences)
        n = w + l
        p = Fraction(sum(math.comb(n, k) for k in range(w, n+1)), 2**n)
        family[name] = p
        tests[name] = dict(wins=w, losses=l, ties=len(differences)-n, raw=float(p), exact=str(p))
    running = Fraction(0)
    for rank, name in enumerate(sorted(family, key=family.get)):
        running = min(Fraction(1), max(running, (6-rank)*family[name]))
        if name in tests:
            tests[name].update(holm6=float(running), holm_exact=str(running))
    gain = haar["mean_bpb"] - cand["mean_bpb"]
    gap = cand["mean_bpb"] - flat["mean_bpb"]
    count = len(cand["binding"])
    hits = sum(cand["binding"])
    delta = hits - sum(add["binding"])
    gates = dict(bpb_holm=tests["bpb"]["holm6"] < .01, binding_holm=tests["binding"]["holm6"] < .01,
                 gain=gain >= .02, gap=gap <= .01, accuracy=hits*10 >= count*9, margin=delta*10 >= count)
    return dict(tests=tests, gain=gain, flat_gap=gap, margin=delta/count, gates=gates,
                verdict="STAGE1_PASS" if all(gates.values()) else "STAGE1_FAIL")


def release(gpu):
    gc.collect()
    if not gpu:
        return 0
    torch.cuda.synchronize()
    if hasattr(torch._C, "_cuda_clearCublasWorkspaces"):
        torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    allocated = torch.cuda.memory_allocated()
    check(allocated == 0, f"allocated_exit={allocated}")
    return allocated


def report(r):
    cfg = r["config"]
    lines = ["# Hermitian-Weft Stage 1", "", f"**{r['verdict']}** on {cfg['device']} "
             f"with {cfg['updates']} updates and {cfg['n']} examples per evaluation.", "",
             "| Arm | C4 BPB | Binding | Analytical FLOPs | Measured FLOPs | Train s | Eval s | Peak B |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for name, m in r["arms"].items():
        lines.append(f"| {name} | {m['mean_bpb']:.8f} | {sum(m['binding'])}/{cfg['n']} | "
                     f"{m['analytical_flops']} | {m['measured_flops']} | {m['train_wall_s']:.2f} | "
                     f"{m['eval_wall_s']:.2f} | {max(m['train_peak_bytes'],m['eval_peak_bytes'])} |")
    lines.extend(["", "Matrix FLOPs count two operations per MAC, dense masked attention and unit "
                  "triangular solves. Measured counts use the first fixed-shape forward and backward "
                  "dispatch trace times the update count. Scalar operations and AdamW are excluded.", "",
                  f"Candidate/flat ratios are {r['ratios']}.", "",
                  "One-sided sign tests exclude ties. Four additional Holm slots have p = 1.", ""])
    for name, t in r["tests"].items():
        lines.append(f"- {name} W/L/T {t['wins']}/{t['losses']}/{t['ties']}, "
                     f"p = {t['raw']:.12g}, Holm-6 = {t['holm6']:.12g}")
    lines.extend(["", f"BPB gain {r['gain']:.8f}, flat gap {r['flat_gap']:+.8f}, "
                  f"binding margin {100*r['margin']:+.4f} pp.", f"Quality gates {r['gates']}.", ""])
    for phase in ("pre", "post"):
        lines.append(f"- {phase} FP32 max difference {max(v['diff'] for v in r[phase].values())}, "
                     "all eight prefix argmax checks passed")
    lines.extend([f"- Chunk parity max difference {r['chunk_diff']}",
                  f"- Exit allocation {r['allocated_exit']} B", f"- NVML {r['nvml']}", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--wiki", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--smoke-cpu", action="store_true")
    args = parser.parse_args()
    hashes, wiki, docs, draws = inputs(args)
    out = args.out_dir
    out.mkdir(exist_ok=True, parents=True)
    gpu = not args.smoke_cpu
    device = "cuda" if gpu else "cpu"
    torch.set_num_threads(2)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    cfg = dict(device=device, d=512 if gpu else 64, updates=1024 if gpu else 4, warmup=51 if gpu else 1,
               n=600 if gpu else 8, seed=328, binding_seed=329, bytes_per_update=4096,
               chunk=32, precision="bf16/fp32" if gpu else "fp32")
    r = dict(config=cfg, hashes=hashes, arms={}, schema="lpi328c.s1.v1")
    print("sealed inputs", hashes, cfg, flush=True)
    with Guard(gpu, out) as guard:
        r["pre"] = causality(make(ARMS[0], cfg["d"], device), guard, "pre")
        r["chunk_diff"] = parity(device)
        release(gpu)
        excluded = {digest(draw) for draw in draws}
        arms = r["arms"]
        for arm in ARMS:
            arms[arm] = train(arm, cfg, wiki, excluded, guard, out, device)
            release(gpu)
        check(len({a["train_sha256"] for a in arms.values()}) == 1, "unmatched bytes")
        ratios = {k: arms["candidate"][k]/arms["flat_sliding8"][k]
                  for k in ("analytical_flops", "measured_flops")}
        check(max(ratios.values()) <= 1.10, "FLOP budget")
        r["ratios"] = ratios
        n = cfg["n"]
        for arm in ARMS:
            evaluate(arm, cfg, arms[arm], docs[:n], draws[:n], guard, out, device)
            release(gpu)
        r.update(compare(arms))
        r["post"] = post_check(cfg, arms["candidate"], guard, out, device)
        r["allocated_exit"] = release(gpu)
    r["nvml"] = guard.stats
    r["wall_s"] = time.monotonic() - START
    if not gpu:
        r["verdict"] = "SMOKE_ONLY"
    path = out / "replay_hermitian_weft_s1.json"
    (out / "HERMITIAN_WEFT_STAGE1_REPORT.md").write_text(report(r))
    write_json(path, r)
    path.with_suffix(".sha256").write_text(digest(path.read_bytes()) + "  " + path.name + "\n")
    print(r["verdict"], r["gates"], r["ratios"], r["nvml"], flush=True)


if __name__ == "__main__":
    main()
