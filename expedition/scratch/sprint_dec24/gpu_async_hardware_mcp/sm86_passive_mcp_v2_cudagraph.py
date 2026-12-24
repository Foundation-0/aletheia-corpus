"""Run once through host_resource_guard. The supervisor checks VRAM after worker exit."""
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import ctypes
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
from async_telemetry_daemon_v2 import Telemetry, STALE, REGIMES

D, L, K, R = 4096, 32, 64, 8
DENSE, FULL, MCP, NULL = "Dense", "Full", "MCP", "Null"
# Each arm occupies each ordinal position once. Keep MCP and Null adjacent.
ORDER = ((DENSE, FULL, MCP, NULL), (NULL, MCP, FULL, DENSE),
         (MCP, NULL, DENSE, FULL), (FULL, DENSE, NULL, MCP))
TRACE = ROOT / "gpu_live_trace_v2.json"
TEMP = ROOT / ".worker_v2.json"
SMI = ["nvidia-smi", "-i", "0", "--format=csv,noheader,nounits"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def supervise():
    if TRACE.exists() or TEMP.exists():
        raise SystemExit("Archive the previous V2 measurement first")
    start = now()
    try:
        subprocess.run([sys.executable, "-I", "-B", __file__, "--worker"],
                       check=True, timeout=58)
    finally:
        elapsed = (now() - start) / 1e9
        for _ in range(10):
            post = float(subprocess.check_output(SMI + ["--query-gpu=memory.used"],
                                                 text=True, timeout=1).strip())
            if post < 50:
                break
            time.sleep(.1)
        print("worker seconds", elapsed, "post-exit nvidia-smi MiB", post, flush=True)
    data = json.loads(TEMP.read_bytes())
    if post >= 50 or data["allocated_exit"] or data["peak_mib"] >= 4096 or elapsed >= 60:
        raise SystemExit("cleanup, time or peak violation")
    data.update(worker_wall_s=elapsed, post_exit_mib=post)
    TEMP.write_text(json.dumps(data, separators=(",", ":"), allow_nan=False) + "\n")
    TEMP.rename(TRACE)
    digest = sha(TRACE.read_bytes())
    TRACE.with_suffix(".sha256").write_text(f"{digest}  {TRACE.name}\n")
    print(digest)


if sys.argv[1:] != ["--worker"]:
    supervise()
    sys.exit(0)

os.environ.setdefault("TRITON_DEFAULT_FP_FUSION", "1")
import torch
import triton
import triton.language as tl


@triton.jit
def _route(Command, Z, Angles, Lut, Ids, Scores, N: tl.constexpr, BITS: tl.constexpr):
    # Common rotation in a group. The shared normalization cancels in
    # Re(a* b) / Re(a* c), where c = a. Only the independent bands matter.
    cmd = tl.load(Command)
    i = tl.arange(0, 32)
    g = tl.arange(0, 4)
    row = (i + ((cmd >> 1) & 1) * 32) % (N*N)
    ptr = Z + row[:, None]*64 + g[None, :]*8
    theta = tl.load(Angles + (cmd & 1)*8 + g)
    co, si = tl.cos(theta)[None, :], tl.sin(theta)[None, :]
    ar, ai = tl.load(ptr), tl.load(ptr + 1)
    br, bi = tl.load(ptr + 2), tl.load(ptr + 3)
    x, y = ar*co-ai*si, ar*si+ai*co
    u, v = br*co-bi*si, br*si+bi*co
    ratio = (x*u+y*v) / (x*x+y*y)
    score = (N-1) - tl.sum(tl.where(g[None, :] < BITS, ratio*(1 << g[None, :]), 0.), 1)
    tl.store(Scores+i, score)
    key = (score + .5).to(tl.int32)
    col = tl.arange(0, 16)
    idx = ((cmd >> 2)*8 + key[:, None])*14 + col[None, :]
    ids = tl.load(Lut + idx, mask=col[None, :] < 14, other=0)
    tl.store(Ids + i[:, None]*16 + col[None, :], ids)


@triton.jit
def _project_u(X, U, H, RANK: tl.constexpr):
    p = tl.program_id(0)
    k = tl.arange(0, 4096)
    x = tl.load(X + p//RANK*4096 + k)
    u = tl.load(U + p%RANK*4096 + k)
    tl.store(H + p, tl.sum(x*u, 0))


@triton.jit
def _packed_rank(X, W, Id, H, V, Out, B: tl.constexpr, COUNT: tl.constexpr,
                 RANK: tl.constexpr, SCALE: tl.constexpr, BM: tl.constexpr, BN: tl.constexpr):
    n = tl.program_id(0) * BN + tl.arange(0, BN)
    m = tl.arange(0, BM)
    k = tl.arange(0, 16)
    if B == 1:
        vec = tl.full((16, BN), 0., tl.float32)
    else:
        acc = tl.full((BM, BN), 0., tl.float32)
    for t in range(COUNT):
        if RANK:
            tile = tl.load(Id + t)
        else:
            tile = t
        bits = tl.load(W + (tile*16 + k[:, None])*4096 + n[None, :]).to(tl.int32)
        for q in tl.static_range(4):
            w = ((bits >> (2*q)) & 3) - 1
            if B == 1:
                x = tl.load(X + tile*64 + q*16 + k)
                vec += x[:, None] * w.to(tl.float32)
            else:
                xx = tl.load(X + m[:, None]*4096 + tile*64 + q*16 + k[None, :],
                             mask=m[:, None] < B, other=0.)
                # Two MMA terms preserve FP32 activations across the chain.
                hi = xx.to(tl.float16)
                lo = (xx - hi.to(tl.float32)).to(tl.float16)
                acc = tl.dot(hi, w.to(tl.float16), acc)
                acc = tl.dot(lo, w.to(tl.float16), acc)
    if B == 1:
        y = tl.sum(vec, 0)[None, :] * SCALE
    else:
        y = acc * SCALE
    for r in tl.static_range(RANK):
        h = tl.load(H + m*RANK + r, mask=m < B, other=0.)
        v = tl.load(V + r*4096 + n)
        y += h[:, None]*v[None, :]
    tl.store(Out + m[:, None]*4096 + n[None, :], y, mask=m[:, None] < B)


def unpack(p):
    return torch.cat([(p >> s) & 3 for s in (0, 2, 4, 6)], dim=1).half().sub_(1).view(-1, D)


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


def make_model(mon, data):
    packed, dense = [], []
    for _ in range(L):
        mon.wait_safe()
        p = torch.zeros((K, 16, D), device="cuda", dtype=torch.uint8)
        for shift in (0, 2, 4, 6):
            draws = torch.randint(0, 4, p.shape, device="cuda", dtype=torch.uint8)
            p |= ((draws + 1) >> 1) << shift
        packed.append(p)
        dense.append(unpack(p))
        torch.cuda.synchronize()
    data["weights"] = []
    for p, w in zip(packed, dense):
        mon.wait_safe()
        data["weights"].append(dict(packed=digest_tensor(p), decoded=digest_tensor(w.to(torch.int8))))
    data["bytes"] = packed[0][0, 0, :256].tolist()
    data["decoded"] = dense[0][:64:16, :256].int().tolist()
    u = torch.randn(L, D, R, device="cuda") / 64
    v = torch.randn(L, R, D, device="cuda") / 32
    rng = random.Random(325)
    routes = [[(8*i+j) % K for j in range(14)] for i in range(8)]
    nulls = [[rng.sample(range(K), 14) for _ in range(8)] for _ in range(64)]
    data.update(routes=routes, nulls=nulls, residual_sha=[digest_tensor(u), digest_tensor(v)])
    lut = torch.tensor([routes]+nulls, device="cuda", dtype=torch.int32)
    return packed, dense, u.transpose(1, 2).contiguous(), v, lut


def make_routing(n):
    z, a = contexts(n, 4095)
    _, b = contexts(n, 1_000_000)
    return (torch.view_as_real(z).float().contiguous(), torch.stack((a,b)).float())


class Stack:
    """Static buffers shared by serial replays. Each layer has an audit tap."""
    def __init__(self, model, x):
        self.model, self.x = model, x
        self.x32 = x.float()
        self.b = len(x)
        self.out = torch.empty((L, self.b, D), device="cuda", dtype=torch.float32)
        self.fp16 = torch.empty_like(self.out, dtype=torch.float16)
        self.h = torch.empty((self.b, R), device="cuda")
        self.command = torch.zeros(1, dtype=torch.int32, device="cuda")
        self.host = torch.zeros_like(self.command, device="cpu", pin_memory=True)
        self.cmd = ctypes.c_int32.from_address(self.host.data_ptr())
        self.ids = torch.empty((L,16), device="cuda", dtype=torch.int32)
        self.scores = torch.empty(L, device="cuda")
        self.addresses = make_routing(8)
        self.graphs = {}

    def launch(self, count, rank):
        packed, dense, u, v, lut = self.model
        b = self.b
        if rank:
            self.command.copy_(self.host, non_blocking=True)
            _route[(1,)](self.command, *self.addresses, lut, self.ids, self.scores,
                         8, 3, num_warps=4)
        x = self.x if count == 0 else self.x32
        scale = math.sqrt(2 / (64 * (count or K)))
        for i in range(L):
            if not count:
                y = torch.mm(x, dense[i], out=self.fp16[i])
                y.mul_(scale)
            else:
                y = self.out[i]
                if rank:
                    _project_u[(b*rank,)](x, u[i], self.h, rank, num_warps=4)
                bn = 128 if b == 32 else 32
                _packed_rank[(D//bn,)](x, packed[i], self.ids[i], self.h, v[i], y,
                                        b, count, rank, scale, 1 if b == 1 else max(b,16),
                                        bn, num_warps=4 if b >= 16 else 2, num_stages=2)
            x = y

    def capture(self, mon):
        for kind in ((0,0), (64,0), *REGIMES):
            mon.wait_safe()
            self.launch(*kind)
            torch.cuda.synchronize()
            mon.wait_safe()
            graph = torch.cuda.CUDAGraph()
            graph.capture_begin()
            self.launch(*kind)
            graph.capture_end()
            self.graphs[kind] = graph
            graph.replay()
            torch.cuda.synchronize()
        # MCP and Null use the very same graph handles with different LUT rows.
        self.replays = {DENSE: (self.graphs[0,0].replay,), FULL: (self.graphs[64,0].replay,)}
        self.replays[MCP] = self.replays[NULL] = tuple(self.graphs[k].replay for k in REGIMES)

    def check(self, mon, data):
        _, dense, u, v, _ = self.model
        for count, rank in self.graphs:
            for table in ((0, 19) if rank else (0,)):
                mon.wait_safe()
                phase = 3 if table else 0
                self.cmd.value = 4*table + phase
                self.graphs[count,rank].replay()
                actual = self.out if count else self.fp16
                ref = self.x32
                errors = []
                scale = math.sqrt(2/(64*(count or K)))
                if rank:
                    lut = data["nulls"][table-1] if table else data["routes"]
                    rows = [lut[(j//8) ^ (j%8)][:count] for j in range(phase//2*32, phase//2*32+L)]
                    if self.ids[:, :count].tolist() != rows:
                        raise ValueError("captured routing")
                    indices = torch.tensor(rows, device="cuda")
                for i in range(L):
                    mon.wait_safe()
                    w, a = dense[i], ref
                    if rank:
                        a = a.view(self.b, K, 64).index_select(1, indices[i]).flatten(1)
                        w = w.view(K,64,D).index_select(0,indices[i]).view(-1,D)
                    new = (a @ w.float()) * scale
                    if rank:
                        new += (ref @ u[i,:rank].T) @ v[i,:rank]
                    ref = new
                    errors.append(((actual[i].float()-ref).norm()/ref.norm()).item())
                data["checks"].append(dict(batch=self.b, tiles=count, rank=rank, table=table,
                                           phase=phase, rel_l2=errors, reference=ref[0,:8].tolist(),
                                           output=actual[-1,0,:8].tolist()))
                if count and not max(errors) < .001:
                    raise ValueError(data["checks"][-1])

    def check_router(self, data):
        for row in data["xor"]:
            n = row["n"]
            offset = int(row["pos"] == 1_000_000)
            addr = make_routing(n)
            scores, masks = [], []
            for phase in range(offset, 4 if n == 8 else 2, 2):
                self.command.fill_(phase)
                _route[(1,)](self.command, *addr, self.model[-1], self.ids, self.scores,
                             n, n.bit_length()-1, num_warps=4)
                scores.extend(self.scores.tolist())
                masks.extend(self.ids[:, :14].tolist())
            row.update(fp32_scores=scores[:n*n], masks=masks[:n*n])
            if any(round(s) != (i//n ^ i%n) for i,s in enumerate(scores[:n*n])):
                raise RuntimeError("FP32 XOR")


def energy(samples, start, end):
    points = [(s["power_ns"], s["power_w"]) for s in samples if start <= s["power_ns"] <= end]
    if len(points) < 4:
        raise ValueError("power undersampled")
    points = [(start, points[0][1])] + points + [(end, points[-1][1])]
    return sum((b-a)*(u+v)/2e9 for (a, u), (b, v) in zip(points, points[1:]))


def measure(mon, stack, block, policy, data):
    first, last = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
    fixed = policy == "Fixed14"
    gated, shuffled = policy in (MCP,NULL) or fixed, policy == NULL
    replays, cmd = stack.replays[MCP if fixed else policy], stack.cmd
    mon.wait_safe()
    torch.cuda.synchronize()
    first.record()
    last.record()
    last.synchronize()
    alloc = torch.cuda.memory_stats()["allocated_bytes.all.allocated"]
    rows = []
    start = end = now()
    while end - start < 300_000_000:
        begin = now()
        # One immutable word. Charge the timer, decode and graph selection.
        # Common fault, pause and freshness checks are included in all walls.
        word = mon.latest
        if gated:
            graph = 0 if fixed else word & 1
            table = (word >> 1) & 127 if shuffled else 0
            replay = replays[graph]
            cost = now() - begin
        else:
            graph = table = cost = 0
            replay = replays[0]
        sample = mon.ring[word >> 8]
        if mon.error or begin - sample["ns"] > STALE:
            raise RuntimeError("sensor fault or stale snapshot") from mon.error
        if sample["paused"]:
            data["interrupted"].append(dict(batch=stack.b, block=block, policy=policy,
                                             start=start, finish=end, steps=rows, pause=sample["seq"]))
            mon.wait_safe()
            return measure(mon, stack, block, policy, data)
        command = (table << 2) | (len(rows) % 4) if gated else 0
        cmd.value = command
        first.record()
        replay()
        last.record()
        last.synchronize()
        end = now()
        rows.append([begin, end, first.elapsed_time(last), cost, word, graph, command])
    allocated = torch.cuda.memory_stats()["allocated_bytes.all.allocated"] - alloc
    if allocated:
        raise RuntimeError("replay allocated CUDA storage")
    joules = energy(mon.ring, start, end)
    return dict(batch=stack.b, block=block, policy=policy, start=start, finish=end, steps=rows,
                joules=joules, replay_allocated=allocated)


def transitions(pairs):
    changes, prev = [], None
    for ns, seq, graph in pairs:
        if prev is not None and graph != prev:
            changes.append([ns, seq, prev, graph])
        prev = graph
    return changes


def run(mon, data):
    torch.cuda.init()
    torch.cuda.set_device(0)
    torch.cuda.set_per_process_memory_fraction(.36, 0)
    torch.cuda.reset_peak_memory_stats(0)
    dev = torch.cuda.get_device_properties(0)
    if (dev.major, dev.minor) != (8, 6) or "3080" not in dev.name:
        raise RuntimeError(dev.name)
    data.update(device=dev.name, sm=86, total_mib=dev.total_memory/2**20,
                torch=str(torch.__version__), cuda=torch.version.cuda, triton=triton.__version__,
                python=platform.python_version())
    print(data["device"], data["torch"], data["triton"], flush=True)
    torch.manual_seed(324)
    torch.backends.cuda.matmul.allow_tf32 = False
    mon.wait_safe()
    data["xor"] = gate_checks()
    if any(r["drift"] > 1e-14 or r["correct"] != r["n"]**2 for r in data["xor"]):
        raise RuntimeError("FP64 XOR")
    model = make_model(mon, data)
    inputs = [torch.randn(b, D, device="cuda", dtype=torch.float16) for b in (1,8,32)]
    stacks = [Stack(model,x) for x in inputs]
    stacks[0].check_router(data)
    for stack in stacks:
        stack.capture(mon)
        stack.check(mon, data)
        print("checked", stack.b, [max(r["rel_l2"]) for r in data["checks"][-6:]], flush=True)
    for stack in stacks:
        for block, order in enumerate(ORDER):
            # Separate the pairs with a fixed-budget diagnostic at the block midpoint.
            arms = order[:2] + ("Fixed14",) + order[2:]
            for policy in arms:
                w = measure(mon, stack, block, policy, data)
                data["windows"].append(w)
                print(stack.b, block, policy, round((w["finish"]-w["start"])/1e6/len(w["steps"]),4),
                      "ms", sum(r[5] for r in w["steps"]), "/", len(w["steps"]), "cool",
                      mon.ring[-1]["gpu_c"], "C", flush=True)
    torch.cuda.synchronize()
    data.update(peak_mib=torch.cuda.max_memory_allocated()/2**20,
                peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20)
    for stack in stacks:
        for graph in stack.graphs.values():
            graph.reset()


def worker():
    data = dict(schema=2, seed=324, d=D, layers=L, tiles=K, rank=R,
                columns="begin_ns end_ns event_ms read_ns word graph command".split(),
                checks=[], windows=[], interrupted=[], regimes=REGIMES,
                sources={f: sha((ROOT/f).read_bytes()) for f in
                         ("sm86_passive_mcp_v2_cudagraph.py", "async_telemetry_daemon_v2.py",
                          "SOP27_WHY_PEEL_GPU_ASYNC_MCP.md")})
    with Telemetry() as mon:
        try:
            mon.wait_safe()
            with torch.inference_mode(), torch.cuda.stream(torch.cuda.Stream()):
                run(mon, data)
        except Exception as exc:
            # Drop tensor references held by unwound frames before auditing cleanup.
            import traceback
            traceback.clear_frames(exc.__traceback__)
            raise
        finally:
            if torch.cuda.is_initialized():
                torch.cuda.synchronize()
                gc.collect()
                if hasattr(torch._C, "_cuda_clearCublasWorkspaces"):
                    torch._C._cuda_clearCublasWorkspaces()
                torch.cuda.empty_cache()
                data["allocated_exit"] = torch.cuda.memory_allocated()
                print("allocated exit", data["allocated_exit"], flush=True)
    data.update(sensors=mon.meta, samples=mon.ring)
    data["sensor_changes"] = transitions((s["published"],s["seq"],s["word"]&1) for s in mon.ring)
    data["mcp_changes"] = transitions((r[0],r[4]>>8,r[5]) for w in data["windows"]
                                      if w["policy"] == MCP for r in w["steps"])
    TEMP.write_text(json.dumps(data, separators=(",", ":"), allow_nan=False))


worker()
