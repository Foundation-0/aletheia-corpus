"""Local K-06 worker. Run via run_stage2b.sh. Each phase owns its CUDA context."""
import gc
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = Path.home()/'hf-releases/dory2-4b-crystalspec-stage1b'
BF = (Path.home()/'.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16'
      /'snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be')
ENGINE = ROOT/'dory2_e2e_crystalspec'
REPORT = HERE/'STAGE2B_VERDICT.json'
sys.path[:0] = list(map(str, [HERE, HERE.parent/"dory2_v7", ROOT/'dory2_stage1b_run', ENGINE, ROOT/'dory2_stage1a']))
import torch
from bench_stage1b_e2e import BenchNvmlMonitor, ENERGY_DISCLAIMER, require
from dory2_crystalspec_engine import Dory2CrystalSpecEngine, StaticDory2State
from dory2_mixed_backend import Sm86MixedBackend
from transformers import AutoTokenizer
from configuration_dory2 import Dory2Config

from inputs import prompts

DEV = torch.device('cuda:0')


def flush(report):
    tmp = REPORT.with_suffix('.tmp')
    with tmp.open('w') as f:
        json.dump(report, f, allow_nan=False, indent=2, sort_keys=True)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(REPORT)


def compile_backend(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'kernel.cu'
        path.write_text(source)
        lib = path.with_suffix('.so')
        subprocess.run(['/opt/cuda/bin/nvcc', '-O3', '-arch=sm_86', '--shared',
                        '-Xcompiler', '-fPIC', str(path), '-o', str(lib)], check=True)
        return Sm86MixedBackend(lib)


def corpus(tok):
    data = json.loads((ROOT/'dory2_stage1a/cal_eval_corpora.json').read_text())
    return tok(data['wt2_eval_text'], add_special_tokens=False)['input_ids']


def worker(phase, monitor):
    tok = AutoTokenizer.from_pretrained(str(BASE), config=Dory2Config.from_pretrained(str(BASE), local_files_only=True), local_files_only=True)
    if phase in ('parallel','test'):
        from parallel import run
        return run(phase, BASE, ENGINE, DEV, prompts(tok), corpus(tok), monitor, compile_backend)
    from compact import quality
    return quality(phase, BASE, BF, DEV, prompts(tok), corpus(tok), tok)


def main(phase):
    require(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'Use K-06')
    require(all(os.getenv(k) == v for k,v in dict(HF_HUB_OFFLINE='1', FLA_TILELANG='0',
                PYTORCH_CUDA_ALLOC_CONF='expandable_segments:True').items()), 'environment')
    report = json.loads(REPORT.read_text()) if REPORT.exists() else {}
    report.pop('gates', None)
    monitor = BenchNvmlMonitor()
    import time
    begin = time.perf_counter()
    start = monitor.total_energy_j()
    torch.cuda.set_device(0)
    torch.empty(1, device=DEV)
    torch.cuda.reset_peak_memory_stats(0)
    report['gpu'] = torch.cuda.get_device_name(0)
    require('RTX 3080' in report['gpu'], 'device')
    report['energy_disclaimer'] = ENERGY_DISCLAIMER
    result = report[phase] = {}
    ok = False
    try:
        with torch.no_grad():
            result.update(worker(phase, monitor))
        torch.cuda.synchronize()
        ok = True
    except Exception:
        result['error'] = traceback.format_exc()
        print(result['error'], flush=True)
    finally:
        result['nvml_peak_gib'] = monitor.peak_used_mib/1024
        result['peak_temp_c'] = monitor.gpu_temp_c
        result['power_samples'] = monitor.power_samples
        result['energy_wh_run'] = (monitor.total_energy_j()-start)/3600
        result['wall_seconds'] = time.perf_counter()-begin
        result['nvml_avg_power_w'] = result['energy_wh_run']*3600/result['wall_seconds']
        result['peak_allocated_gib'] = torch.cuda.max_memory_allocated(0)/2**30
        flush(report)
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        result['end_allocated_bytes'] = torch.cuda.memory_allocated(0)
        monitor.close()
        flush(report)
        print(phase, 'peak GiB', result['nvml_peak_gib'], 'end bytes', result['end_allocated_bytes'], flush=True)
    return 0 if ok and not result['end_allocated_bytes'] else 1


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1]))
