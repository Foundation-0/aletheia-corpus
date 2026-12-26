"""CrystalSpec Stage-1 Kill Gate — Modal app (H200, hard wall <= $0.40).

CPU-AUTHORED: verified by py_compile + AST + the R4 CPU suite on the laptop.
The ONLY launch path is an explicit, human-approved
    modal run modal_stage1_app.py [--target-mode w4] [--draft-mode both] [--smoke-test]
after the $0 preflight gate passes. No retries, one container, no warm pool.

Default primary run: --target-mode w4 (packed W4A16_g128 striped Triton + G6 P=132
Farey split_K), real Astra Rank-4 shared-E_0 + W4 1L manifold drafter bake-off,
real 2x2 Delta_lock, KV-cached CUDA-graph decode + NVML tok/J gates.

Budget envelope (Astra ledger rates): H200 $0.001386/s + 2 CPU cores $0.0000131/core-s
+ 16 GiB RAM $0.00000222/GiB-s = $0.00144772/s. timeout=360 s backstop (~$0.52 max);
in-worker watchdog flushes STAGE1_VERDICT.json and aborts at max_wall_s=300 s /
max_usd=$0.40, whichever first (keeping cumulative Phase-1 Modal spend <= $2.40 < $2.50).

R4: zero bare asserts; explicit RuntimeError everywhere.
"""
from __future__ import annotations

import gc
import json
import sys
import threading
import time
from pathlib import Path

import modal

APP_NAME = "crystalspec-stage1"
MODEL_ID = "Qwen/Qwen3-4B"
H200_USD_PER_S = 0.001386
CPU_USD_PER_CORE_S = 0.0000131
RAM_USD_PER_GIB_S = 0.00000222
N_CPU = 2
RAM_GIB = 16
HARD_USD_CAP = 0.40
TIMEOUT_S = 360
WORKER_DEADLINE_S = 300
VOL_NAME = "crystalspec-stage1-cache"
VOL_MOUNT = "/cache"
PKG_REMOTE = "/root/crystalspec"
TARGET_MODES = ("w4", "q2_islands", "both")
DRAFT_MODES = ("rank4_shared_e0", "w4_1l_tree", "both")
SEED = 325241

app = modal.App(APP_NAME)
image = (
    modal.Image.debian_slim(python_version="3.12")
    .pip_install(
        "torch==2.15.0", "numpy==2.5.5", "transformers==5.24.0",
        "accelerate==1.11.0", "pynvml>=12.0.0", "huggingface_hub==2.4.0",
        "datasets==5.2.0", "hf_transfer",
    )
    .env({"HF_HOME": f"{VOL_MOUNT}/hf", "HF_HUB_ENABLE_HF_TRANSFER": "1",
          "TOKENIZERS_PARALLELISM": "false"})
    .add_local_dir(Path(__file__).parent, remote_path=PKG_REMOTE)
)
volume = modal.Volume.from_name(VOL_NAME, create_if_missing=True)


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


class BudgetWatchdog:
    """In-worker hard dollar + wall deadline. Modal timeout=360 is the backstop."""

    def __init__(self, hard_usd_cap: float = HARD_USD_CAP,
                 deadline_s: float = WORKER_DEADLINE_S,
                 max_usd: float | None = None,
                 max_wall_s: float | None = None):
        self.t0 = time.monotonic()
        self.hard_usd_cap = hard_usd_cap if max_usd is None else max_usd
        self.deadline_s = deadline_s if max_wall_s is None else max_wall_s
        self.max_usd = self.hard_usd_cap
        self.max_wall_s = self.deadline_s
        self.rate = H200_USD_PER_S + N_CPU * CPU_USD_PER_CORE_S + RAM_GIB * RAM_USD_PER_GIB_S

    def elapsed_s(self) -> float:
        return time.monotonic() - self.t0

    def spent_usd(self) -> float:
        return self.elapsed_s() * self.rate

    def check(self, label: str) -> None:
        if self.elapsed_s() > self.deadline_s:
            raise RuntimeError(f"budget[wall]: {label} at {self.elapsed_s():.1f}s > {self.deadline_s}s")
        if self.spent_usd() > self.hard_usd_cap:
            raise RuntimeError(f"budget[usd]: {label} accrued ${self.spent_usd():.4f} > ${self.hard_usd_cap}")


def _flush_verdict(verdict: dict) -> str:
    out_dir = Path(VOL_MOUNT) / "out"
    out_dir.mkdir(parents=True, exist_ok=True)
    path = out_dir / "STAGE1_VERDICT.json"
    path.write_text(json.dumps(verdict, indent=2, sort_keys=True, default=str))
    volume.commit()
    return str(path)


@app.function(image=image, gpu="H200", timeout=TIMEOUT_S, volumes={VOL_MOUNT: volume},
              cpu=N_CPU, memory=RAM_GIB * 1024, retries=0, max_containers=1,
              buffer_containers=0)
def stage1(target_mode: str, draft_mode: str, smoke_test: bool, seed: int = SEED) -> dict:
    require(target_mode in TARGET_MODES, f"cli: bad --target-mode {target_mode!r}")
    require(draft_mode in DRAFT_MODES, f"cli: bad --draft-mode {draft_mode!r}")
    sys.path.insert(0, PKG_REMOTE)
    import torch
    import stage1_runtime as rt

    watchdog = BudgetWatchdog()
    verdict: dict = {"app": APP_NAME, "status": "RUNNING", "target_mode": target_mode,
                     "draft_mode": draft_mode, "smoke_test": bool(smoke_test), "seed": seed,
                     "model_id": None if smoke_test else MODEL_ID}
    stop_timer = threading.Event()

    def deadline_flush():
        if stop_timer.wait(WORKER_DEADLINE_S):
            return
        verdict["status"] = "FAIL"
        verdict["error"] = f"watchdog: hard deadline {WORKER_DEADLINE_S}s / ${HARD_USD_CAP}"
        verdict["elapsed_s"] = watchdog.elapsed_s()
        verdict["accrued_usd"] = watchdog.spent_usd()
        try:
            _flush_verdict(verdict)
        except Exception:
            pass

    timer = threading.Thread(target=deadline_flush, daemon=True)
    timer.start()
    try:
        cfg = {"smoke": bool(smoke_test), "target_mode": target_mode,
               "draft_mode": draft_mode, "seed": seed,
               "cache_dir": f"{VOL_MOUNT}/data", "steps": 200}
        result = rt.run_stage1(cfg, watchdog)
        verdict.update(result)
    except Exception as exc:
        verdict["status"] = "FAIL"
        verdict["error"] = repr(exc)
    finally:
        stop_timer.set()
        verdict["elapsed_s"] = watchdog.elapsed_s()
        verdict["accrued_usd"] = watchdog.spent_usd()
        verdict["verdict_path"] = _flush_verdict(verdict)
        gc.collect()
        torch.cuda.empty_cache()
        leaked = torch.cuda.memory_allocated()
        verdict["exit_allocated_bytes"] = leaked
        _flush_verdict(verdict)
        require(leaked == 0, f"teardown[leak]: {leaked} bytes still allocated at exit")
    return verdict


@app.local_entrypoint()
def main(target_mode: str = "w4", draft_mode: str = "both",
         smoke_test: bool = False, seed: int = SEED):
    require(target_mode in TARGET_MODES,
            f"cli: --target-mode must be one of {TARGET_MODES}, got {target_mode!r}")
    require(draft_mode in DRAFT_MODES,
            f"cli: --draft-mode must be one of {DRAFT_MODES}, got {draft_mode!r}")
    print(f"[crystalspec-stage1] target={target_mode} draft={draft_mode} "
          f"smoke_test={smoke_test} seed={seed} cap=${HARD_USD_CAP} timeout={TIMEOUT_S}s "
          f"worker_deadline={WORKER_DEADLINE_S}s")
    verdict = stage1.remote(target_mode, draft_mode, smoke_test, seed)
    print(json.dumps(verdict, indent=2, sort_keys=True, default=str))


if __name__ == "__main__":
    print("This is a Modal app. Direct execution does nothing. Launch only via:\n"
          "  modal run modal_stage1_app.py --target-mode {w4,q2_islands,both} "
          "--draft-mode {rank4_shared_e0,w4_1l_tree,both} [--smoke-test]\n"
          "after the $0 local preflight gate passes.")
