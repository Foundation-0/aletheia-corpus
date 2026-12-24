"""Independent FP32 audit chains, graph capture, epoch-paired wall observations."""
import ctypes
import hashlib
import math
import random
import time
from time import perf_counter_ns as now

import torch
from kernels_v3 import (K,D,L,R,_route,_packed_rank,gate_checks,contexts,project,unpack)
from telemetry_v3 import STALE, PERIOD, REGIMES

sha = lambda x: hashlib.sha256(x).hexdigest()
DENSE, FULL, MCP, NULL = "Dense", "Full", "MCP", "Null"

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
        self.part = torch.empty((32,self.b,R),device="cuda")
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
                    project(x, u[i], self.h, self.part, rank)
                bn = 64 if b == 32 else 32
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
                errors, local = [], []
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
                    prev = self.x32 if i == 0 else actual[i-1].float()
                    inp = prev
                    if rank:
                        a = a.view(self.b, K, 64).index_select(1, indices[i]).flatten(1)
                        inp = prev.view(self.b,K,64).index_select(1,indices[i]).flatten(1)
                        w = w.view(K,64,D).index_select(0,indices[i]).view(-1,D)
                    new = (a @ w.float()) * scale
                    if rank:
                        new += (ref @ u[i,:rank].T) @ v[i,:rank]
                    one = (inp @ w.float()) * scale
                    if rank:
                        one += (prev @ u[i,:rank].T) @ v[i,:rank]
                    local.append(((actual[i].float()-one).norm()/one.norm()).item())
                    ref = new
                    errors.append(((actual[i].float()-ref).norm()/ref.norm()).item())
                data["checks"].append(dict(batch=self.b, tiles=count, rank=rank, table=table,
                                           phase=phase, rel_l2=errors, local_l2=local, reference=ref[0,:8].tolist(),
                                           output=actual[-1,0,:8].tolist()))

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



def warm(mon, graph, seconds):
    start = now()
    while now()-start < seconds*1e9:
        mon.wait_safe()
        graph.replay()
        torch.cuda.synchronize()
    return [start,now()]


def window(mon, stack, policy, seconds):
    # A whole pair takes a single snapshot. Reject both members on a boundary.
    paired = policy in ("pair","switch")
    fixed = policy == "Fixed"
    first, last = (torch.cuda.Event(enable_timing=True) for _ in range(2))
    first.record()
    last.record()
    last.synchronize()
    choices = stack.replays[MCP]
    other = stack.replays[DENSE if paired or fixed else policy][0]
    rows, crossed = [], []
    alloc = torch.cuda.memory_stats()["allocated_bytes.all.allocated"]
    start = now()
    while now()-start < seconds*1e9:
        word = mon.latest
        sample = mon.ring[word >> 8]
        if mon.error or now()-sample["ns"] > STALE:
            raise RuntimeError("telemetry stale")
        if sample["paused"]:
            mon.wait_safe()
            continue
        if paired and now()-sample["ns"] > 46_000_000:
            time.sleep(.0005)
            continue
        if paired:
            if policy == "switch":
                order = ("Fixed","Cool")
            else:
                order = (MCP,NULL)
            if len(rows)%2:
                order = order[::-1]
        else:
            order = (policy,)
        group = []
        changed = False
        phase = len(rows)%4
        for arm in order:
            begin = now()
            if paired or fixed:
                # Charge the packed read, graph decode and table choice per arm.
                snapshot = mon.latest
                idx = snapshot & 1 if policy == "pair" else int(arm=="Cool")
                table = (snapshot >> 1)&127 if arm==NULL else 0
                replay = choices[idx]
                cost = now()-begin
            else:
                snapshot, replay, idx, table, cost = word, other, 0, 0, 0
            changed |= snapshot != word
            if mon.error:
                raise RuntimeError("hardware fault")
            stack.cmd.value = table*4+phase
            first.record()
            replay()
            last.record()
            last.synchronize()
            end = now()
            group.append([arm,begin,end,first.elapsed_time(last),cost,word,idx,table*4+phase])
        if paired and (changed or mon.latest != word or end-sample["ns"]>=PERIOD):
            crossed.append(group)
        else:
            rows.append(group)
    if torch.cuda.memory_stats()["allocated_bytes.all.allocated"] != alloc:
        raise RuntimeError("CUDA allocation inside replay")
    return dict(b=stack.b,policy=policy,rows=rows,crossed=crossed,start=start,end=now())


def synthetic(mon, data):
    data.update(xor=gate_checks(),checks=[],windows=[])
    model = make_model(mon,data)
    inputs = [torch.randn(b,D,device="cuda",dtype=torch.float16) for b in (1,8,32)]
    stacks = [Stack(model,x) for x in inputs]
    stacks[0].check_router(data)
    for s in stacks:
        s.capture(mon)
        s.check(mon,data)
        print("FP32 chain",s.b,[max(c["rel_l2"]) for c in data["checks"][-6:]],flush=True)
    data["warm"] = warm(mon,stacks[2].graphs[0,0],2.1)
    # Separate the stress cycle from compilation and preheat. No policy overrides.
    time.sleep(1.5)
    limit = now()+5_000_000_000
    while mon.latest & 1 and now()<limit:
        time.sleep(.05)
    data["cycle_start"] = len(mon.ring)
    # Run round robin through the ramp to observe both regimes on the same inputs.
    for _ in range(10):
        for s in stacks:
            data["windows"].append(window(mon,s,"pair",.12))
    for s in stacks:
        for arm in ["pair","Fixed","Full","Dense","Dense","Full","Fixed","pair","switch"]:
            warm(mon,s.graphs[{"Dense":(0,0),"Full":(64,0)}.get(arm,(14,8))],.16)
            w = window(mon,s,arm,.65 if arm=="pair" else .42)
            data["windows"].append(w)
            print(s.b,arm,len(w["rows"]),sum(g[0][6] for g in w["rows"]),flush=True)
    data["cycle_end"] = len(mon.ring)
    for s in stacks:
        for g in s.graphs.values():
            g.reset()
