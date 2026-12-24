"""Run once through host_resource_guard. The supervisor checks VRAM after worker exit."""
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import time
from time import perf_counter_ns as now

ROOT = Path(__file__).resolve().parent
PYTHON = Path.home() / ".venvs/aletheia-gpu/bin/python3"
if (__name__ != "__main__" or os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1"
        or Path(sys.executable) != PYTHON or not sys.flags.isolated or not sys.dont_write_bytecode):
    raise SystemExit("Use guarded aletheia-gpu python3 -I -B")
sys.path.insert(0, str(ROOT))
from async_telemetry_daemon import Telemetry, Decision, interlock

D, L, K, R = 4096, 32, 64, 8
DENSE, FULL, MCP, SYNC, NULL = ("dense_fp16_blind", "ungated_ternary_bulk",
                                "async_hardware_mcp", "sync_nvidia_smi_poll",
                                "shuffled_telemetry_null")
CASES = [(DENSE, "cublas"), (FULL, "torch"), (FULL, "triton"),
         (MCP, "torch"), (MCP, "triton"), (SYNC, "triton"), (NULL, "triton")]
SMI = ["nvidia-smi", "-i", "0", "--format=csv,noheader,nounits"]
QUERY = "temperature.gpu,power.draw,memory.used,clocks.sm,clocks.mem,clocks_event_reasons.active"
TRACE = ROOT / "gpu_live_trace.json"
TEMP = ROOT / ".worker.json"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def supervise():
    if TRACE.exists() or TEMP.exists():
        raise SystemExit("Refusing to overwrite a measurement")
    start = now()
    try:
        subprocess.run([sys.executable, "-I", "-B", __file__, "--worker"],
                       check=True, timeout=84)
    finally:
        elapsed = (now() - start) / 1e9
        for _ in range(10):
            post = float(subprocess.check_output(SMI + ["--query-gpu=memory.used"],
                                                 text=True, timeout=1).strip())
            if post < 50:
                break
            time.sleep(.1)
        print("post-exit nvidia-smi MiB", post, flush=True)
    data = json.loads(TEMP.read_bytes())
    data.update(worker_wall_s=elapsed, post_exit_mib=post)
    TEMP.write_text(json.dumps(data, separators=(",", ":"), allow_nan=False) + "\n")
    TEMP.rename(TRACE)
    digest = sha(TRACE.read_bytes())
    TRACE.with_suffix(".sha256").write_text(f"{digest}  {TRACE.name}\n")
    print(digest)
    if post >= 50 or data["allocated_exit"] or data["peak_mib"] >= 4096:
        raise SystemExit("cleanup or peak violation")


if sys.argv[1:] != ["--worker"]:
    supervise()
    sys.exit(0)

import torch
import triton
import triton.language as tl


@triton.jit
def _packed(X, W, Id, Out, B: tl.constexpr, COUNT: tl.constexpr, BM: tl.constexpr,
            BN: tl.constexpr, GATED: tl.constexpr):
    # Layout [input tile, k % 16, output]. Four K slices per byte.
    m = tl.arange(0, BM)
    n = tl.program_id(0) * BN + tl.arange(0, BN)
    k = tl.arange(0, 16)
    acc = tl.full((BM, BN), 0., tl.float32)
    for t in range(COUNT):
        if GATED:
            tile = tl.load(Id + t).to(tl.int32)
        else:
            tile = t
        bits = tl.load(W + (tile * 16 + k[:, None]) * 4096 + n[None, :])
        for q in tl.static_range(4):
            w = (((bits.to(tl.int32) >> (2 * q)) & 3) - 1).to(tl.float16)
            x = tl.load(X + m[:, None]*4096 + tile*64 + q*16 + k[None, :],
                        mask=m[:, None] < B, other=0.)
            acc = tl.dot(x, w, acc)
    tl.store(Out + m[:, None]*4096 + n[None, :], acc.to(tl.float16), mask=m[:, None] < B)


def fused(x, p, ids):
    b = x.shape[0]
    out = torch.empty_like(x)
    _packed[(128,)](x, p, ids if ids is not None else p, out, b,
                    64 if ids is None else ids.numel(), max(16, b), 32,
                    ids is not None, num_warps=2, num_stages=2)
    return out


def unpack(p):
    return torch.cat([(p >> s) & 3 for s in (0, 2, 4, 6)], dim=1).half().sub_(1).view(-1, D)


def eager(x, p, ids):
    if ids is not None:
        p = p.index_select(0, ids)
        x = x.view(len(x), K, 64).index_select(1, ids).flatten(1)
    return x @ unpack(p)


def contexts(n, pos):
    # One 64-real-dimensional address for every ordered pair of keys.
    keys = torch.arange(n*n, device="cuda")
    shift = torch.arange(8, device="cuda") % (n.bit_length()-1)
    u, v = [((a[:, None] >> shift) & 1).double() for a in (keys // n, keys % n)]
    bits = torch.stack((u, v, u, v), -1)
    z = torch.complex(1-bits, bits) / math.sqrt(32)
    angles = torch.tensor([pos * 10000**(-g/8) for g in range(8)],
                          dtype=torch.float64, device="cuda")
    return z, angles


def hermitian_group8_64_rope(z, angles, n):
    rotated = z * torch.polar(torch.ones_like(angles), angles)[:, None]
    a, b, c, d = rotated.unbind(-1)
    ab, cd = a.conj()*b, c.conj()*d
    phi = torch.stack((ab.real, (a.conj()*c).real, (a.conj()*d).real,
                       (b.conj()*c).real, (b.conj()*d).real, cd.real,
                       ab.imag, cd.imag), -1).flatten(1)
    phi = torch.nn.functional.normalize(phi, dim=1)
    # (0,2) is a same-key reference. Ratios undo both unit normalizations.
    bands = phi.view(-1, 8, 8)[:, :n.bit_length()-1]
    dot = bands[:, :, 0] / bands[:, :, 1]
    return phi, n - 1 - (dot * (1 << torch.arange(dot.size(1), device="cuda"))).sum(1)


def gate_checks():
    checks = []
    for n in (4, 8):
        keys = torch.arange(n*n, device="cuda")
        target = (keys // n) ^ (keys % n)
        base, _ = hermitian_group8_64_rope(*contexts(n, 0), n)
        for pos in (4095, 1_000_000):
            z, angles = contexts(n, pos)
            phi, score = hermitian_group8_64_rope(z, angles, n)
            checks.append(dict(n=n, pos=pos, features=phi.tolist(), scores=score.tolist(),
                               drift=(phi-base).abs().max().item(),
                               correct=int((score.round() == target).sum().item())))
    return checks


def digest_tensor(t):
    return sha(t.contiguous().cpu().numpy().tobytes())


def setup_sample(mon):
    # Compilation and CUDA context creation can hold the GIL. No work is
    # launched during this wait. Inference itself never retries a stale read.
    until = now() + 500_000_000
    while not mon.error and now() - mon.latest.sampled > 70_000_000 and now() < until:
        time.sleep(.005)
    mon.read()


def make_model(mon, data):
    packed, dense = [], []
    for _ in range(L):
        setup_sample(mon)
        p = torch.zeros((K, 16, D), device="cuda", dtype=torch.uint8)
        for shift in (0, 2, 4, 6):
            draws = torch.randint(0, 4, p.shape, device="cuda", dtype=torch.uint8)
            p |= ((draws + 1) >> 1) << shift
        packed.append(p)
        dense.append(unpack(p))
        torch.cuda.synchronize()
    data["weights"] = []
    for p, w in zip(packed, dense):
        setup_sample(mon)
        data["weights"].append(dict(packed=digest_tensor(p), decoded=digest_tensor(w.to(torch.int8))))
    data["bytes"] = packed[0][0, 0, :256].tolist()
    data["decoded"] = dense[0][:64:16, :256].int().tolist()
    u = torch.randn(L, D, R, device="cuda") / 64
    v = torch.randn(L, R, D, device="cuda") / 32
    rng = random.Random(325)
    routes = [[(8*i+j) % K for j in range(14)] for i in range(8)]
    nulls = [[rng.sample(range(K), 14) for _ in range(8)] for _ in range(64)]
    data.update(routes=routes, nulls=nulls, residual_sha=[digest_tensor(u), digest_tensor(v)])
    lut = torch.tensor([routes]+nulls, device="cuda")
    addresses = [contexts(8, t) for t in (4095, 1_000_000)]
    return (packed, dense, {8: (u, v), 4: (u[:, :, :4].half(), v[:, :4].half())},
            lut, addresses)


def routing(model, step, table, count):
    z, angles = model[-1][step % 2]
    start = (step // 2 % 2)*L
    _, scores = hermitian_group8_64_rope(z[start:start+L], angles, 8)
    return model[3][table].index_select(0, scores.round().long())[:, :count]


def check_kernels(mon, model, x):
    packed, dense, _, lut, _ = model
    rows = []
    for count in (64, 14, 8):
        setup_sample(mon)
        ids = None if count == 64 else lut[0, 5, :count]
        ref_x, ref_w = x, dense[0]
        if ids is not None:
            ref_x = x.view(len(x), K, 64).index_select(1, ids).flatten(1)
            ref_w = ref_w.view(K, 64, D).index_select(0, ids).view(-1, D)
        ref = ref_x.float() @ ref_w.float()
        for fn in (eager, fused):
            y = fn(x, packed[0], ids).float()
            err = ((y-ref).norm()/ref.norm()).item()
            rows.append(dict(batch=len(x), tiles=count, backend=fn.__name__, rel_l2=err,
                             reference=ref[0, :8].tolist(), output=y[0, :8].tolist()))
            if not err < .002:
                raise RuntimeError(rows[-1])
    return rows


def projection_stack(model, x, policy, backend, step, action, table, mon):
    packed, dense, residuals, _, _ = model
    gated = policy not in (DENSE, FULL)
    if gated:
        ids = routing(model, step, table, action.tile_budget).unbind()
        u, v = residuals[action.active_rank]
        if action.precision_mode != {torch.float16: "fp16", torch.float32: "fp32"}[u.dtype]:
            raise ValueError("residual precision")
    scale = math.sqrt(2 / (64 * (action.tile_budget if gated else K)))
    fn = eager if backend == "torch" else fused
    for i in range(L):
        if mon.error:
            raise RuntimeError("sensor abort") from mon.error
        if policy == DENSE:
            y = x @ dense[i]
        else:
            y = fn(x, packed[i], ids[i] if gated else None)
        y.mul_(scale)
        if gated:
            y.add_(((x.to(u.dtype) @ u[i]) @ v[i]).half())
        x = y
    return x


def sync_poll():
    line = subprocess.check_output(SMI + ["--query-gpu=" + QUERY], text=True, timeout=2).strip()
    c, _, mem, _, _, flags = line.split(",")
    interlock(dict(gpu_c=int(c), throttle=int(flags.strip(), 0), vram_mib=float(mem)))
    return line


def energy(samples, start, end):
    points = [(s["power_ns"], s["power_w"]) for s in samples if start <= s["power_ns"] <= end]
    if len(points) < 5:
        raise ValueError("power undersampled")
    points = [(start, points[0][1])] + points + [(end, points[-1][1])]
    return sum((b-a)*(u+v)/2e9 for (a, u), (b, v) in zip(points, points[1:]))


def measure(mon, model, x, policy, backend):
    first, last = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats(0)
    start = now()
    rows = []
    steady = None
    while steady is None or now() - steady < 1_000_000_000:
        j = len(rows)
        # Common safety watchdog is outside the policy timer for blind controls.
        if policy in (DENSE, FULL):
            mon.read()
        begin = now()
        poll, snap, table, cost = None, None, 0, 0
        if policy not in (DENSE, FULL):
            t = now()
            snap = mon.read()
            action = snap.action
            if policy == NULL:
                table = 1 + snap.shuffled_key
            if policy == SYNC:
                poll = sync_poll()
                mon.read()
            cost = now() - t
        else:
            action = Decision(K, 0, "fp16")
        first.record()
        y = projection_stack(model, x, policy, backend, j, action, table, mon)
        last.record()
        last.synchronize()
        end = now()
        rows.append([begin, end, first.elapsed_time(last), cost,
                     snap.seq if snap else None, *action, table, poll])
        if steady is None and end - start >= 850_000_000:
            steady = now()
    finish = end
    mon.read()
    kept = [r for r in rows if r[0] >= steady]
    n = len(kept)
    seconds = (finish-steady)/1e9
    joules = energy(list(mon.ring), steady, finish)
    wall = seconds*1e3/n
    overhead = sum(r[3] for r in kept)/1e3/n
    stats = dict(wall_ms=wall, event_ms=sum(r[2] for r in kept)/n, steps=n,
                 nvml_avg_power_w=joules/seconds, energy_j_per_step=joules/n,
                 energy_j_per_token=joules/n/len(x), edp_js=joules/n*wall/1000,
                 telemetry_us=overhead, telemetry_pct=overhead/(10*wall),
                 peak_mib=torch.cuda.max_memory_allocated(0)/2**20)
    print(len(x), policy, backend, stats, flush=True)
    return dict(batch=len(x), policy=policy, backend=backend, steady=steady, finish=finish,
                steps=rows, stats=stats, output_norm=y.float().norm().item())


def run(mon, data):
    torch.cuda.init()
    torch.cuda.set_device(0)
    torch.cuda.set_per_process_memory_fraction(.38, 0)
    torch.cuda.reset_peak_memory_stats(0)
    dev = torch.cuda.get_device_properties(0)
    if (dev.major, dev.minor) != (8, 6) or "3080" not in dev.name:
        raise RuntimeError(dev.name)
    data.update(device=dev.name, sm=86, total_mib=dev.total_memory/2**20,
                torch=str(torch.__version__), cuda=torch.version.cuda, triton=triton.__version__,
                python=platform.python_version(), nvcc=subprocess.check_output(
                    [shutil.which("nvcc"), "--version"], text=True).strip())
    print(data["device"], data["torch"], data["triton"], flush=True)
    torch.manual_seed(324)
    torch.backends.cuda.matmul.allow_tf32 = False
    setup_sample(mon)
    data["xor"] = gate_checks()
    model = make_model(mon, data)
    data["live_masks"] = [routing(model, j, 0, 14).tolist() for j in range(4)]
    inputs = {b: torch.randn(b, D, device="cuda", dtype=torch.float16) for b in (1, 8, 32)}
    data["kernel_checks"] = []
    for x in inputs.values():
        data["kernel_checks"].extend(check_kernels(mon, model, x))
    data["setup_peak_mib"] = torch.cuda.max_memory_allocated()/2**20
    data["windows"] = []
    rng = random.Random(324)
    for x in inputs.values():
        order = CASES.copy()
        rng.shuffle(order)
        for p, b in order:
            setup_sample(mon)
            if mon.ring[-1]["gpu_c"] >= 75:
                while mon.ring[-1]["gpu_c"] > 72:
                    mon.read()
                    time.sleep(.1)
            data["windows"].append(measure(mon, model, x, p, b))
    data["peak_mib"] = max(data["setup_peak_mib"], *(w["stats"]["peak_mib"] for w in data["windows"]))


def worker():
    data = dict(schema=1, seed=324, d=D, layers=L, tiles=K, rank=R,
                columns="begin_ns end_ns event_ms read_ns seq tiles rank precision table smi".split(),
                sources={f: sha((ROOT/f).read_bytes()) for f in
                         ("sm86_passive_mcp_bench.py", "async_telemetry_daemon.py")})
    with Telemetry() as mon:
        try:
            with torch.inference_mode():
                run(mon, data)
        finally:
            if torch.cuda.is_initialized():
                torch.cuda.synchronize()
                gc.collect()
                if hasattr(torch._C, "_cuda_clearCublasWorkspaces"):
                    torch._C._cuda_clearCublasWorkspaces()
                torch.cuda.empty_cache()
                data["allocated_exit"] = torch.cuda.memory_allocated()
                print("allocated exit", data["allocated_exit"], flush=True)
    data.update(sensors=mon.meta, samples=list(mon.ring))
    TEMP.write_text(json.dumps(data, separators=(",", ":"), allow_nan=False))


worker()
