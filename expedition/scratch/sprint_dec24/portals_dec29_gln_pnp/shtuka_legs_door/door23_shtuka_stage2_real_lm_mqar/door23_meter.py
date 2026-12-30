"""GPU-only measurements. CPU smoke leaves physical measurements absent."""
import math
import subprocess
import threading
import time

import torch
from door23_data import require

now = time.perf_counter
LIMIT = 4 * 1024**3
DEVICES = ('NVIDIA GeForce RTX 3080', 'GeForce RTX 3080', 'NVIDIA GeForce RTX 3080 Laptop GPU')


def energy(samples, start, end, tokens):
    points = [(t,w) for t,w,_ in samples if start <= t <= end]
    require(len(points) >= 5 and tokens > 0 and end > start, 'insufficient power coverage')
    series = [(start, points[0][1]), *points, (end, points[-1][1])]
    gap = max(b-a for (a,_),(b,_) in zip(series,series[1:]))
    require(gap < 0.40, 'power sample gap')
    joules = sum((b-a)*(w+v)*0.5 for (a,w),(b,v) in zip(series,series[1:]))
    require(math.isfinite(joules) and joules > 0, 'invalid integrated energy')
    return dict(power_samples=len(points), max_sample_gap_s=gap, nvml_avg_power_w=joules/(end-start),
                energy_j_per_tok=joules/tokens, energy_tok_per_j=tokens/joules,
                energy_wh_run=joules/3600, tokens=tokens, wall_s=end-start,
                start_s=start, end_s=end)


class Board:
    def __init__(self, start):
        props = torch.cuda.get_device_properties(0)
        require(props.name in DEVICES, 'unapproved GPU')
        self.name = props.name
        self.uuid = str(props.uuid)
        if not self.uuid.startswith('GPU-'):
            self.uuid = 'GPU-' + self.uuid
        self.start = start
        self.samples = []
        self.error = None
        self.stop = threading.Event()
        self.worker = threading.Thread(target=self.poll, daemon=True)
        self.sample()
        self.worker.start()

    def sample(self):
        cmd = ['nvidia-smi', '-i', self.uuid, '--query-gpu=power.draw,memory.used',
               '--format=csv,noheader,nounits']
        line = subprocess.check_output(cmd, text=True, timeout=2)
        w, mib = map(float, line.strip().split(','))
        require(0 < w < 1000 and 0 < mib < 4096, 'bad NVML reading or board memory limit')
        self.samples.append((now()-self.start, w, int(mib*1024**2)))

    def poll(self):
        try:
            while not self.stop.wait(0.025):
                self.sample()
        except Exception as e:
            self.error = str(e)

    def close(self):
        self.stop.set()
        self.worker.join()
        self.sample()
        require(self.error is None, self.error)


class Run:
    def __init__(self, gpu, start):
        self.gpu, self.start = gpu, start
        self.device = 'cuda' if gpu else 'cpu'
        self.tokens = 0
        self.peak, self.reserved = 0, 0
        self.meter = None
        if gpu:
            require(torch.cuda.device_count() == 1, 'expose one GPU')
            props = torch.cuda.get_device_properties(0)
            require(props.name in DEVICES, 'GPU allowlist')
            torch.cuda.set_per_process_memory_fraction(min(1., 3.5*1024**3/props.total_memory), 0)
            torch.cuda.reset_peak_memory_stats()
            self.meter = Board(start)

    def sync(self):
        if self.gpu:
            torch.cuda.synchronize()

    def check(self):
        if self.gpu:
            self.peak = max(self.peak, torch.cuda.max_memory_allocated())
            self.reserved = max(self.reserved, torch.cuda.max_memory_reserved())
            require(max(self.reserved, self.peak) < LIMIT, 'VRAM limit')
            require(now()-self.start < 580, 'suite deadline')
            require(self.meter.error is None, self.meter.error)

    @torch.inference_mode()
    def measure(self, model, ids):
        if not self.gpu:
            out = model(ids)
            require(bool(torch.isfinite(out).all()), 'smoke inference nonfinite')
            return dict(tokens=ids.numel(), tok_s=None, wall_s=None, nvml_avg_power_w=None,
                        energy_tok_per_j=None, energy_j_per_tok=None, energy_wh_run=None,
                        peak_allocated_bytes=None, power_samples=0)
        self.check()
        torch.cuda.reset_peak_memory_stats()
        self.sync()
        start = now()
        while now()-start < 0.50:
            for _ in range(4):
                model(ids)
            self.sync()
        loops = 0
        start = now()-self.start
        while True:
            for _ in range(4):
                out = model(ids)
                del out
            self.sync()
            loops += 4
            end = now()-self.start
            if end-start >= 1.50:
                break
        require(bool(torch.isfinite(model(ids)).all()), "inference nonfinite")
        tokens = loops*ids.numel()
        self.tokens += tokens
        self.check()
        return dict(**energy(self.meter.samples.copy(),start,end,tokens), forwards=loops,
                    tok_s=tokens/(end-start), peak_allocated_bytes=torch.cuda.max_memory_allocated())

    def finish(self):
        if not self.gpu:
            return dict(nvml_avg_power_w=None, energy_j_per_tok=None, energy_tok_per_j=None,
                        energy_wh_run=None, wall_s=None, peak_allocated_bytes=None,
                        exit_allocated_bytes=None, power_samples=0)
        self.sync()
        self.check()
        before_clear = torch.cuda.memory_allocated()
        # Release the library-owned workspace before reading live tensor bytes.
        torch._C._cuda_clearCublasWorkspaces()
        torch.cuda.empty_cache()
        self.sync()
        self.meter.close()
        self.check()
        samples = self.meter.samples
        return dict(**energy(samples,samples[0][0],samples[-1][0],self.tokens),
                    suite_wall_s=now()-self.start, power_source='nvidia-smi', uuid=self.meter.uuid,
                    raw_s_w_bytes=samples, peak_sampled_board_bytes=max(x[2] for x in samples),
                    peak_allocated_bytes=self.peak, peak_reserved_bytes=self.reserved,
                    before_workspace_clear_bytes=before_clear,
                    exit_allocated_bytes=torch.cuda.memory_allocated())
