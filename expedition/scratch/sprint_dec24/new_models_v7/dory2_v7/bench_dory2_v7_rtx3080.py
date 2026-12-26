"""Local K-06 worker. Run via run_stage2.sh. Each phase owns its CUDA context."""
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
REPORT = HERE/'STAGE2_VERDICT.json'
sys.path[:0] = list(map(str, [HERE, ROOT/'dory2_stage1b_run', ENGINE, ROOT/'dory2_stage1a']))
import torch
from bench_stage1b_e2e import BenchNvmlMonitor, ENERGY_DISCLAIMER, require
from dory2_crystalspec_engine import Dory2CrystalSpecEngine, StaticDory2State
from dory2_mixed_backend import Sm86MixedBackend
from transformers import AutoTokenizer
from configuration_dory2 import Dory2Config
from wy_gdp_lowering import lower_cuda, check_real_prefixes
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


def wy_bench(tok):
    source = (ENGINE/'dory2_mixed_sm86.cu').read_text()
    alt = compile_backend(lower_cuda(source))
    engine = Dory2CrystalSpecEngine(BASE, DEV)
    st = StaticDory2State(engine.config, 128, 4, 'per_loop', DEV)
    # Capture the first visit to each distinct physical layer, retaining its real gates.
    samples = {}
    seq = engine.be.gdp_step_fused

    def tap(conv, ba, a, dt, state, out, state_hist=None):
        if a.data_ptr() not in samples:
            samples[a.data_ptr()] = (conv.contiguous().clone(), ba.contiguous().clone(), a, dt)
        return seq(conv, ba, a, dt, state, out, state_hist)

    engine.be.gdp_step_fused = tap
    n = 32
    engine.prefill(torch.tensor(corpus(tok)[:n], device=DEV), st, 4)
    require(len(samples) == 23, 'GDP layer count')
    states = torch.zeros_like(st.gdp_states[:23])
    out = torch.empty((23, n, 3072), device=DEV, dtype=torch.bfloat16)
    hist = torch.empty((2,n,96,64,32), device=DEV)
    errors, readout, extra = [], [], []
    for i, args in enumerate(samples.values()):
        for j, fn in enumerate((seq, alt.gdp_step_fused)):
            hist[j,-1].zero_()
            fn(*args, hist[j,-1], out[j], hist[j,:-1])
        errors.append((hist[0]-hist[1]).abs().max().item())
        extra.append(check_real_prefixes(args,hist))
        readout.append((out[0].float()-out[1].float()).abs().max().item())
    del hist
    require(all(torch.isfinite(torch.tensor(errors+readout))), 'nonfinite GDP')
    metrics = {}
    for label, fn in [('sequential',seq), ('wy',alt.gdp_step_fused)]:
        for m in (1,n):
            def run():
                for i, (conv, ba, a, dt) in enumerate(samples.values()):
                    fn(conv[:m], ba[:m], a, dt, states[i], out[i,:m])
            stream = torch.cuda.Stream()
            stream.wait_stream(torch.cuda.current_stream())
            with torch.cuda.stream(stream):
                run()
            torch.cuda.synchronize()
            graph = torch.cuda.CUDAGraph()
            with torch.cuda.graph(graph):
                run()
            torch.cuda.reset_peak_memory_stats(0)
            times = []
            for _ in range(11):
                states.zero_()
                start, end = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
                start.record()
                for _ in range(50):
                    graph.replay()
                end.record()
                end.synchronize()
                times.append(start.elapsed_time(end)/50)
            metrics[f'{label}_{m}'] = dict(median_ms=sorted(times)[5], samples_ms=times,
                                          peak_bytes=torch.cuda.max_memory_allocated(0))
            del graph
    for m in (1,n):
        base, new = metrics[f'sequential_{m}'], metrics[f'wy_{m}']
        metrics[f'delta_{m}'] = dict(ms=new['median_ms']-base['median_ms'],
                                    peak_bytes=new['peak_bytes']-base['peak_bytes'],
                                    speedup=base['median_ms']/new['median_ms'])
    engine.close()
    return dict(layers=23, prefixes_per_layer=n, fp32_state_max=max(errors),
                fp64_real_state_max=max(x for x,y in extra), fp32_query_max=max(y for x,y in extra),
                layer_maxima=errors, bf16_readout_max=max(readout), replay=metrics,
                scope='23 physical GDP kernels captured on first WT2 visit, CUDA graph, M=1/32')


def generation(phase, tok, monitor):
    from adaptive import Runner, benchmark, frontier, stabilize
    source = stabilize((ENGINE/"dory2_mixed_sm86.cu").read_text())
    engine = Dory2CrystalSpecEngine(BASE, DEV, backend=compile_backend(source))
    st = StaticDory2State(engine.config, 512, 4, "per_loop", DEV)
    runner = Runner(engine, st)
    if phase == "strict":
        result = benchmark(runner, prompts(tok), monitor)
    elif phase == "frontier":
        result = frontier(runner, corpus(tok)[:256])
    else:
        raise ValueError(phase)
    engine.close()
    return result


def worker(phase, monitor):
    tok = AutoTokenizer.from_pretrained(str(BASE), config=Dory2Config.from_pretrained(str(BASE), local_files_only=True), local_files_only=True)
    if phase == 'wy':
        return wy_bench(tok)
    if phase == 'quality':
        from quantize_dory2_v7_sq4_a3 import quality
        return quality(BASE, BF, corpus(tok), prompts(tok), DEV)
    return generation(phase, tok, monitor)


def main(phase):
    require(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'Use K-06')
    require(all(os.getenv(k) == v for k,v in dict(HF_HUB_OFFLINE='1', FLA_TILELANG='0',
                PYTORCH_CUDA_ALLOC_CONF='expandable_segments:True').items()), 'environment')
    report = json.loads(REPORT.read_text()) if REPORT.exists() else {}
    report.pop('gates', None)
    monitor = BenchNvmlMonitor()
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
        flush(report)
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        result['end_allocated_bytes'] = torch.cuda.memory_allocated(0)
        monitor.close()
        flush(report)
        print(phase, result, flush=True)
    return 0 if ok and not result['end_allocated_bytes'] else 1


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1]))
