"""One-job paired Scale-3 QAT pilot. --plan is CPU/stdlib only."""
import argparse
import gc
import hashlib
import json
import math
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path


COMMIT = "831c08dee7f186323389fd70d6a515c87de7b116"
MANIFEST = "535b79eefa06efeecb02b513a5720d428ca2831e23727327b8ddd0e0f51797d7"
BINARY = "457ae4e378a3f498f470a1fe2105ffe5817772c3c797161cfa2d29138c0b13ad"
VAL = {"val_wt103_sha256": "9124f9c90dc048b72e3445d414669ad71c1cffcbd849245ff80dd8a5677f8974",
       "val_fwedu_sha256": "c450d5520c63ade27463b231c3eca6f31578379fad8b7e6c3245212037bf327e"}
PLAN = dict(commit=COMMIT, binary_sha256=BINARY, train_steps=32, eval_batches=8,
            batch_size=4, seq_len=256, seed=2108, learning_rate=.0001,
            arms=["ternary", "e8"], timeout_seconds=2700, worker_seconds=2470,
            eval_splits=list(VAL), protocol="warm start; fixed row scales; matched core STE QAT")


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Power:
    """Timestamped trapezoidal integration; report no efficiency on telemetry failure."""
    def __init__(self):
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.sample, daemon=True)
        self.n, self.j, self.dt, self.temp, self.mask, self.unknown = 0, 0., 0., 0., 0, 0
        self.gap = 0.
        self.error = None

    def sample(self):
        try:
            import pynvml as nv
            nv.nvmlInit()
            try:
                handle = nv.nvmlDeviceGetHandleByIndex(0)
                supported = nv.nvmlDeviceGetSupportedClocksThrottleReasons(handle)
                prev = None
                while True:
                    tick = time.monotonic()
                    w = nv.nvmlDeviceGetPowerUsage(handle)/1000
                    mask = nv.nvmlDeviceGetCurrentClocksThrottleReasons(handle)
                    self.mask |= mask
                    self.unknown |= mask & ~supported
                    self.temp += nv.nvmlDeviceGetTemperature(handle, nv.NVML_TEMPERATURE_GPU)
                    if prev is not None:
                        dt = tick-prev[0]
                        self.dt += dt
                        self.gap = max(dt, self.gap)
                        self.j += dt*(w+prev[1])/2
                    prev = tick, w
                    self.n += 1
                    if self.stop.is_set():
                        break
                    self.stop.wait(max(0., tick+.01-time.monotonic()))
            finally:
                nv.nvmlShutdown()
        except Exception as exc:
            self.error = type(exc).__name__

    def finish(self, tokens):
        self.stop.set()
        self.thread.join(timeout=3)
        ok = self.n > 1 and self.dt > 0 and self.j > 0 and not self.error and not self.thread.is_alive()
        return dict(nvml_avg_power_w=self.j/self.dt if ok else None,
                    energy_j_per_tok=self.j/tokens if ok and tokens else None,
                    energy_tok_per_j=tokens/self.j if ok and tokens else None,
                    energy_wh_run=self.j/3600 if ok else None, samples=self.n, seconds=self.dt,
                    gpu_temp_c=self.temp/self.n if ok else None, throttle_mask=self.mask if ok else None,
                    unknown_bits=self.unknown if ok else None, max_gap_s=self.gap,
                    measured_hz=(self.n-1)/self.dt if ok else None, exception=self.error,
                    energy_power_status="UNCONTROLLED_DATACENTER_PROVISIONAL" if ok else "NVML_UNAVAILABLE",
                    denominator="both arms' train and held-out forward target tokens; not decode J/tok")


def e8_project(t, x):
    # Torch GPU realization of the 16-bit rectangular shaping used by the CPU
    # codec. All arithmetic here is training precision, not the exact-Q oracle.
    z = x.reshape(-1, 8)
    best = cost = None
    for offset in (-1., -1.5):
        target = z-offset
        a = t.floor(target+.5).clamp_(0, 3)
        err = a-target
        up = (1+2*err).masked_fill(a == 3, float("inf"))
        down = (1-2*err).masked_fill(a == 0, float("inf"))
        j = t.minimum(up, down).argmin(1, keepdim=True)
        direction = t.where(up.gather(1, j) < down.gather(1, j), 1., -1.)
        a.scatter_add_(1, j, a.sum(1, keepdim=True).remainder(2)*direction)
        q = a+offset
        d = (z-q).square().sum(1, keepdim=True)
        if best is None:
            best, cost = q, d
        else:
            best = t.where(d < cost, q, best)
    return best.reshape_as(x)


def add_qat(torch, model, manifest, raw, arm):
    import numpy as np
    from torch.nn.utils import parametrize

    class PackedSTE(torch.nn.Module):
        def __init__(self, scales):
            super().__init__()
            self.register_buffer("scale", scales)

        def forward(self, master):
            with torch.no_grad():
                quant = torch.empty_like(master)
                for j in range(0, len(master), 256):
                    scale = self.scale[j:j+256]
                    z = master[j:j+256]/scale.clamp_min(1e-12)
                    q = e8_project(torch, z) if arm == "e8" else (z > .5).float()-(z < -.5).float()
                    quant[j:j+256] = q*scale
            return master + (quant-master).detach()

    model.requires_grad_(False)
    total = 0
    for key, rec in manifest["entries"].items():
        if rec["kind"] != "ternary5_packed":
            continue
        name = key.removesuffix(".packed")
        mod = model.get_submodule(name)
        scale_rec = manifest["entries"][name+".row_scale"]
        scales = np.frombuffer(raw, dtype="<f4", offset=scale_rec["offset"], count=rec["M"]).copy()
        require(mod.weight.numel() == rec["M"]*rec["K"] and rec["K"] % 8 == 0, "shape")
        total += mod.weight.numel()
        mod.weight.requires_grad_(True)
        parametrize.register_parametrization(mod, "weight", PackedSTE(
            torch.tensor(scales, device="cuda").view(-1, 1)), unsafe=True)
    require(total == 122159104, "unmatched core")
    return total


def gpu_codec_check(t):
    """Independent exhaustive distance comparison on finite-book probes before spending on QAT."""
    w = t.arange(65536, device="cuda", dtype=t.int64)
    digits = (w[:, None] >> (2*t.arange(7, device="cuda"))) & 3
    last = 2*((w >> 14) & 1)+(digits.sum(1) & 1)
    table = t.cat((digits, last[:, None]), dim=1).float()-(1+.5*(w >> 15)[:, None])
    require(t.equal(e8_project(t, table), table), "GPU book round trip")
    gen = t.Generator(device="cuda").manual_seed(2108)
    for x in t.randint(-32, 33, (32, 8), generator=gen, device="cuda").float()/8:
        q = e8_project(t, x)
        require((x-q).square().sum().item() == (x-table).square().sum(1).min().item(),
                "GPU finite nearest")


def experiment(metrics):
    import numpy as np
    import torch
    import torch.nn.functional as fn
    from benchmarks.datasets import load_scale2_open_text_mixture
    from hone.export_sram import load_hone_sram_into_model
    from torch.nn.utils.parametrize import cached

    require(torch.cuda.device_count() == 1, "requires one remote GPU")
    gpu_codec_check(torch)
    metrics["gpu_book_roundtrips"] = 65536
    path = Path("/input")
    require(hashlib.sha256((path/"manifest.json").read_bytes()).hexdigest() == MANIFEST, "manifest")
    raw = (path/"hone_scale2_167bpw.hsram").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == BINARY, "checkpoint")
    # Reproduce the train-only BPE and disjoint streams. Reject a tokenizer or
    # data revision mismatch rather than evaluating trained weights on wrong IDs.
    ds = load_scale2_open_text_mixture()
    require(all(ds["info"].get(k) == v for k, v in VAL.items()), "Scale-2 validation digest mismatch")
    metrics["data"] = ds["info"]
    bs, seed = PLAN["batch_size"], PLAN["seed"]
    val = {k: ds[k].iter_eval_batches(bs, PLAN["eval_batches"], "cuda")
           for k in ("val_wt103", "val_fwedu")}
    monitor = Power()
    monitor.thread.start()
    try:
        for arm in PLAN["arms"]:
            torch.manual_seed(seed)
            rng = np.random.default_rng(seed)
            model, manifest = load_hone_sram_into_model(path, "cuda")
            n = add_qat(torch, model, manifest, raw, arm)
            opt = torch.optim.AdamW((p for p in model.parameters() if p.requires_grad),
                                    lr=PLAN["learning_rate"], weight_decay=0)
            arm_result = metrics["arms"][arm] = dict(shadow_weights=n, train_ce=[], eval={})
            model.train()
            for _ in range(PLAN["train_steps"]):
                x, y = ds["train_mix"].sample_batch(bs, rng, "cuda")
                opt.zero_grad(set_to_none=True)
                with cached(), torch.autocast("cuda", dtype=torch.bfloat16):
                    logits, _ = model(x, early_exit_eval=False)
                    loss = fn.cross_entropy(logits.flatten(0, 1).float(), y.flatten())
                require(math.isfinite(loss.item()), "non-finite training loss")
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1., error_if_nonfinite=True)
                opt.step()
                metrics["tokens"] += y.numel()
                arm_result["train_ce"].append(loss.item())
            model.eval()
            with torch.no_grad(), cached(), torch.autocast("cuda", dtype=torch.bfloat16):
                for split, batches in val.items():
                    total, tokens = 0., 0
                    for x, y in batches:
                        logits, _ = model(x, early_exit_eval=False)
                        total += fn.cross_entropy(logits.flatten(0, 1).float(), y.flatten(),
                                                  reduction="sum").item()
                        tokens += y.numel()
                    require(tokens == PLAN["eval_batches"]*bs*PLAN["seq_len"], "incomplete eval")
                    metrics["tokens"] += tokens
                    arm_result["eval"][split] = dict(nll=total/tokens, ppl=math.exp(total/tokens),
                                                     tokens=tokens)
            del opt, logits, loss, model
            gc.collect()
            torch.cuda.empty_cache()
        torch.cuda.synchronize()
    finally:
        metrics["energy"] = monitor.finish(metrics["tokens"])
    diff = {k: metrics["arms"]["e8"]["eval"][k]["nll"]-metrics["arms"]["ternary"]["eval"][k]["nll"]
            for k in val}
    require(all(math.isfinite(v) for v in diff.values()), "non-finite heldout result")
    metrics["e8_minus_ternary_nll"] = diff
    metrics["verdict"] = ("INCOMPLETE_TELEMETRY" if metrics["energy"]["energy_j_per_tok"] is None
                          else "PILOT_PASS" if max(diff.values()) < 0 else "PILOT_FALSIFY")


def worker():
    require(os.getenv("HONE_JOB") == "REMOTE", "use the gated Jobs launcher")
    def stop(_sig, _frame):
        raise TimeoutError("worker wall clock")
    signal.signal(signal.SIGALRM, stop)
    signal.alarm(PLAN["worker_seconds"])
    m = dict(plan=PLAN, arms={}, tokens=0, verdict="INCOMPLETE")
    try:
        subprocess.run([sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                        "datasets==4.4.1", "tokenizers==0.22.1", "nvidia-ml-py==13.580.82",
                        f"https://codeload.github.com/Moissanite-Labs/hone/tar.gz/{COMMIT}"],
                       check=True, timeout=550)
        experiment(m)
    except Exception as exc:
        m["error"] = type(exc).__name__ + ": " + str(exc)[:320]
        raise
    finally:
        signal.alarm(0)
        text = json.dumps(m, allow_nan=False, separators=(",", ":"))
        Path("stage2_metrics.json").write_text(text+"\n")
        print("HONE_STAGE2_METRICS="+text, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--plan", action="store_true")
    if p.parse_args().plan:
        print(json.dumps(PLAN, sort_keys=True))
    else:
        worker()
