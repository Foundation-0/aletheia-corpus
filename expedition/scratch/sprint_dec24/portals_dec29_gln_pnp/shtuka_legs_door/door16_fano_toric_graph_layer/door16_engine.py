"""Matched training and evaluation. Imported only after the protocol seal is checked."""
import ctypes as ct
import gc
import hashlib
import json
import math
import threading
import time

import torch
from torch.nn import functional as F

from door16_protocol import FULL, SMOKE, REPEATS, assess, check
from door16_tasks import EVAL, VIEWS, batch, check_tables, train_length
from fano_toric_layer import (ALPHA, ARMS, FanoToricApexLayer, Reasoner, budget, random_lines)
from verify_door16_fano_toric_exact import CHI, cross


class MemoryInfo(ct.Structure):
    _fields_ = [(name,ct.c_ulonglong) for name in ("total","free","used")]


class BoardMonitor:
    """Read-only NVML binding, resolved by CUDA UUID rather than physical ordinal."""
    def __init__(self, uuid):
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.call("nvmlInit_v2")
        self.handle = ct.c_void_p()
        self.samples = []
        self.board_peak = 0
        self.stop = threading.Event()
        self.error = None
        try:
            key = "GPU-"+str(uuid).removeprefix("GPU-")
            self.call("nvmlDeviceGetHandleByUUID",ct.c_char_p(key.encode()),ct.byref(self.handle))
            self.sample()
            self.thread = threading.Thread(target=self.sample_loop,daemon=True)
            self.thread.start()
        except BaseException:
            self.call("nvmlShutdown")
            raise

    def call(self,name,*args):
        rc = getattr(self.lib,name)(*args)
        check(rc == 0, f"{name} returned {rc}")

    def sample(self):
        value = ct.c_uint()
        self.call("nvmlDeviceGetPowerUsage", self.handle, ct.byref(value))
        check(0 < value.value < 1000000,"invalid power")
        info = MemoryInfo()
        self.call("nvmlDeviceGetMemoryInfo",self.handle,ct.byref(info))
        check(0 < info.used <= info.total,"invalid board memory")
        self.board_peak = max(self.board_peak,info.used)
        self.samples.append((time.perf_counter(),value.value/1000))

    def sample_loop(self):
        try:
            while not self.stop.wait(0.10):
                self.sample()
        except BaseException as exc:
            self.error = str(exc)

    def finish(self,tokens):
        self.stop.set()
        self.thread.join()
        try:
            check(self.error is None, f"power sampler failed {self.error}")
            self.sample()
            s = self.samples
            elapsed = s[-1][0]-s[0][0]
            gaps = [b[0]-a[0] for a,b in zip(s,s[1:])]
            check(len(s) >= 3 and max(gaps) <= 2.0 and tokens > 0,"telemetry gap")
            joules = math.fsum((q[0]-p[0])*(q[1]+p[1])/2 for p,q in zip(s,s[1:]))
            return dict(nvml_avg_power_w=joules/elapsed, nvml_samples=len(s),
                        nvml_max_gap_seconds=max(gaps), nvml_board_peak_bytes=self.board_peak,
                        energy_j_per_tok=joules/tokens,
                        energy_wh_run=joules/3600, measured_seconds=elapsed)
        finally:
            self.call("nvmlShutdown")


def finite(tensor,reason):
    check(bool(tensor.isfinite().all()),reason)


def digest_tensor(hasher,tensor):
    data = tensor.detach().cpu().contiguous()
    finite(data,"nonfinite replay data")
    hasher.update(str((tuple(data.shape),str(data.dtype))).encode())
    hasher.update(data.numpy().tobytes())


def audit(device,schedule):
    check_tables()
    core = FanoToricApexLayer().to(device)
    inputs = torch.randint(-6,7,(3,23,42),generator=torch.Generator().manual_seed(160)).double()
    state,u,v = inputs.to(device).unbind(0)
    expected = torch.tensor([[int(z) for z in cross(a,b)] for a,b in
                             zip(inputs[1].tolist(), inputs[2].tolist(),strict=True)],device=device,dtype=u.dtype)
    check(torch.equal(expected,core.cross(u,v)), "torch vs exact")
    gate = state.clone()
    gate[:,::7] += ALPHA*state[:,1::7]
    goal = float(CHI)*gate + ALPHA*(expected+v)
    check(torch.equal(core(state,u,v,v),goal),"hybrid gate")
    for seed in schedule["seeds"]:
        lines = random_lines(seed)
        control = FanoToricApexLayer(lines).to(device)
        e = torch.eye(7,device=device)
        check(bool((control.cross(e[:,None,:].expand(7,7,7),e[None,:,:].expand(7,7,7))
                    .square().sum(-1) != 1-torch.eye(7,device=device)).any()),"C must violate Lagrange")
    counts = {}
    for task,lengths in EVAL.items():
        for train in (True,False):
            sizes = (range(2,13) if task == "T2" else [train_length(task,0)]) if train else lengths
            for length in sizes:
                costs = {arm:budget(task,arm,length,train) for arm in ARMS}
                for metric in ("params","forward_flops","cell_flops"):
                    values = [c[metric] for c in costs.values()]
                    check(100*max(values) <= (100 if metric=="params" else 105)*min(values),
                          "matching failure "+metric)
                counts[f"{task}/{length}/{'train' if train else 'eval'}"] = costs
    return counts


def t1_probes(x,edges,labels):
    roles = x.gather(1,edges[...,None].expand_as(x))
    gram = roles @ roles.transpose(1,2)
    attn = torch.softmax(gram/7**0.5,-1)
    output_gram = attn @ gram @ attn.transpose(1,2)
    gram_pred = (output_gram[:,0,1] > output_gram[:,0,2]).long()
    u,v,w = roles.unbind(1)
    phi = (FanoToricApexLayer().to(x.device).cross(u,v)*w).sum(1)
    check(bool((phi.abs() >= 1).all()),"T1 margin")
    check(torch.equal(gram.view(VIEWS,-1,3,3),gram.view(VIEWS,-1,3,3)[:1].expand(VIEWS,-1,-1,-1)),
          "Gram views")
    for mat,y in zip(gram.view(VIEWS,-1,9).cpu(),labels.view(VIEWS,-1).cpu(),strict=True):
        # Every Gram stratum, including collisions, must have a 50:50 label split.
        groups = {}
        for key,label in zip(mat.tolist(),y.tolist(),strict=True):
            groups[tuple(key)] = groups.get(tuple(key),0)+2*label-1
        check(not any(groups.values()), "Gram stratum imbalance")
    gram_hits = (gram_pred == labels).view(VIEWS,-1).sum(1).tolist()
    core_hits = ((phi > 0).long() == labels).view(VIEWS,-1).sum(1).tolist()
    check(gram_hits == [len(labels)//(2*VIEWS)]*VIEWS and core_hits == [len(labels)//VIEWS]*VIEWS,
          "reference separation")
    return dict(gram_hits=gram_hits,core_hits=core_hits,minimum_margin=int(phi.abs().min()))


@torch.no_grad()
def evaluate(model, data, length, arm, seed, hasher):
    x,edges,labels,perms = data
    views,n = perms.shape
    check(views == VIEWS,"missing views")
    # Scramble the actual feature and incidence rows jointly, keeping targets fixed.
    order = (perms+n*torch.arange(views,device=x.device)[:,None]).flatten()
    if model.task == "T1":
        logit,state = model(x,edges)
    else:
        logit,state,early = model(x,edges,probe=True)
        digest_tensor(hasher,early)
    scrambled,_ = model(x[order],edges[order])
    for obj in (logit,state,scrambled):
        digest_tensor(hasher,obj)
    pred = logit.argmax(-1)
    null = scrambled.argmax(-1)
    check(torch.equal(null,pred[order]),"batch order affects decisions")
    def hits(ok):
        return ok.view(views,n).sum(1).tolist()
    row = dict(seed=seed, arm=arm, case=f"{model.task}/{length}",
               hits=hits(pred == labels), scrambled=hits(null == labels),
               state_rms=state.square().mean().sqrt().item(), state_max=state.abs().max().item(),
               loss=F.cross_entropy(logit,labels).item())
    if model.task == "T1" and arm == "F":
        row.update(t1_probes(x,edges,labels))
    if model.task != "T1":
        row["state_rms_at_12"] = early.square().mean().sqrt().item()
        row["rms_growth_from_12"] = row["state_rms"]/row["state_rms_at_12"]
        row["displacement_rms"] = (state-early).square().mean().sqrt().item()
    if model.task == "T3":
        row["reach_hits"] = hits(pred//2 == labels//2)
        row["parity_hits"] = hits(pred%2 == labels%2)
    return row


def sync(device):
    if device == "cuda":
        torch.cuda.synchronize()


def fit(task,arm,seed,device,training,testing,schedule):
    torch.random.default_generator.manual_seed(seed)
    model = Reasoner(task,arm,seed).to(device)
    nparams = sum(p.numel() for p in model.parameters() if p.requires_grad)
    check(nparams == budget(task,arm,train_length(task,0),True)["params"], "actual params")
    opt = torch.optim.AdamW(model.parameters(),lr=0.003,weight_decay=0.01,foreach=False,fused=False)
    hasher = hashlib.sha256()
    curve = []
    for step,(x,edges,y) in enumerate(training):
        if step == schedule["warmup"]:
            sync(device)
            start = time.perf_counter()
        opt.zero_grad(set_to_none=True)
        logits,state = model(x,edges,supervise=True)
        loss = F.cross_entropy(logits.flatten(0,-2),y.flatten())
        loss.backward()
        norm = torch.nn.utils.clip_grad_norm_(model.parameters(),1.0,foreach=False)
        opt.step()
        curve.append((loss.detach(),norm.detach()))
        if step == 0:
            check(all(p.grad is not None and bool(p.grad.abs().sum() > 0)
                      for p in model.parameters()),"disconnected trainable tensor")
    sync(device)
    elapsed = time.perf_counter()-start
    steps = len(training)-schedule["warmup"]
    ms = 1000*elapsed/steps
    tokens = sum(t[0].size(0)*t[0].size(1) for t in training[schedule["warmup"]:])
    timing = dict(task=task,arm=arm,seed=seed,ms_per_step=ms,tokens_per_s=tokens/elapsed,
                  steps=steps,batch=schedule["batch"])
    trace = torch.stack([torch.stack(item) for item in curve])
    digest_tensor(hasher,trace)
    for p in model.parameters():
        digest_tensor(hasher,p)
        digest_tensor(hasher,p.grad)
        for t in opt.state[p].values():
            finite(t,"nonfinite optimizer")
    model.eval()
    rows = [evaluate(model,data,length,arm,seed,hasher) for length,data in testing.items()]
    summary = dict(task=task,arm=arm,seed=seed,params=nparams,initial_loss=trace[0,0].item(),
                   last_loss=trace[-1,0].item(),max_grad_norm=trace[:,1].max().item(),
                   digest=hasher.hexdigest())
    return rows,summary,timing


def run_grid(schedule,device):
    results,learned,timings = [],[],[]
    tokens = 0
    for pos,seed in enumerate(schedule["seeds"]):
        for num,task in enumerate(EVAL):
            base = seed*10000+num*1000
            training = [tuple(t.to(device) for t in batch(task,schedule["batch"],train_length(task,i),
                                                          base+i,False)) for i in range(schedule["updates"])]
            testing = {length:tuple(t.to(device) for t in batch(task,schedule["test"],length,
                                                                  base+500+length,True))
                       for length in EVAL[task]}
            offset = (pos+num)%len(ARMS)
            for arm in ARMS[offset:]+ARMS[:offset]:
                rows,summary,timing = fit(task,arm,seed,device,training,testing,schedule)
                results.extend(rows)
                learned.append(summary)
                timings.append(timing)
                tokens += sum(x.size(0)*x.size(1) for x,_,_ in training)
                tokens += 2*sum(x.size(0)*x.size(1) for x,_,_,_ in testing.values())
            del training,testing
    payload = dict(records=results,learning=learned,tokens=tokens)
    fingerprint = hashlib.sha256(json.dumps(payload,sort_keys=True,allow_nan=False).encode()).hexdigest()
    return payload,timings,fingerprint


def clean_cuda():
    gc.collect()
    torch.cuda.synchronize()
    if hasattr(torch._C,"_cuda_clearCublasWorkspaces"):
        torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    return torch.cuda.memory_allocated()


def execute(smoke,receipt):
    device = "cpu" if smoke else "cuda"
    schedule = SMOKE if smoke else FULL
    receipt.update(torch_version=str(torch.__version__),schedule=schedule)
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.use_deterministic_algorithms(True)
    torch.set_float32_matmul_precision("highest")
    gpu = not smoke
    monitor = None
    tokens = 0
    telemetry = dict(board=None,nvml_avg_power_w=None,energy_j_per_tok=None,energy_wh_run=None,
                     nvml_samples=0,nvml_board_peak_bytes=None,peak_allocated_bytes=None,peak_reserved_bytes=None,
                     exit_allocated_bytes=None)
    receipt["telemetry"] = telemetry
    if gpu:
        check(torch.cuda.is_available() and torch.cuda.device_count() == 1,"one visible CUDA device required")
        props = torch.cuda.get_device_properties(0)
        check(props.name in ("NVIDIA GeForce RTX 3080","GeForce RTX 3080","NVIDIA GeForce RTX 3080 Laptop GPU"),"requires RTX 3080")
        telemetry.update(board=props.name,uuid=str(props.uuid))
        torch.cuda.manual_seed_all(160)
        check(torch.cuda.memory_allocated() == 0, "nonzero CUDA allocation at entry")
        torch.cuda.reset_peak_memory_stats()
    try:
        receipt["costs"] = audit(device,schedule)
        if gpu:
            sync(device)
            monitor = BoardMonitor(props.uuid)
        replay = []
        for repetition in range(REPEATS):
            payload,times,digest = run_grid(schedule,device)
            replay.append(digest)
            tokens += payload["tokens"]
            if repetition == 0:
                receipt.update(payload,timings=times)
        receipt.update(replay_sha256=replay,finite=True,measured_input_tokens=tokens)
        check(len(set(replay)) == 1 and len(replay) >= 2,"training replay diverged")
    finally:
        if gpu:
            try:
                if monitor is not None:
                    telemetry.update(monitor.finish(tokens))
            finally:
                telemetry.update(peak_allocated_bytes=torch.cuda.max_memory_allocated(),
                                 peak_reserved_bytes=torch.cuda.max_memory_reserved(),
                                 exit_allocated_bytes=clean_cuda())
                check(telemetry["exit_allocated_bytes"] == 0, "CUDA leak")
        else:
            check(not torch.cuda.is_initialized(),"CPU path initialized CUDA")
            receipt["cuda_initialized"] = False
    verdict = assess(receipt["records"],receipt["timings"],smoke,telemetry)
    receipt.update(verdict)
    if smoke:
        # Do not make the sealed CPU receipt depend on wall clock noise.
        receipt["cpu_timing_rows_checked"] = len(receipt.pop("timings"))
        receipt.pop("median_candidate_to_mha_ms_ratio")
    receipt["verdict"] = "CPU_SMOKE_ONLY" if smoke else ("PASS" if verdict["stage1_pass"] else "KILL")
