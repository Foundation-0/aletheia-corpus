"""Door 26 sealed CPU smoke, isolated GPU preflight, and single full CUDA run."""
import argparse
import gc
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import traceback

START = time.perf_counter()
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
os.environ.update(HF_HUB_OFFLINE='1', HF_DATASETS_OFFLINE='1', CUBLAS_WORKSPACE_CONFIG=':4096:8',
                  TRITON_DEFAULT_FP_FUSION='0')
if __name__ == '__main__' and '--smoke' in sys.argv:
    os.environ['CUDA_VISIBLE_DEVICES'] = ''

import torch
import pyarrow
import triton

from csp1_models import architecture_table, PURE
from door23_data import corpus, digest, require
from door23_meter import Run, now, energy, DEVICES, LIMIT
import door26_tasks as tasks
import verify_door26_exact as oracle

FILES = ('PREREG_DOOR26_STAGE2B.md', 'triton_csp1_scan.py', 'csp1_models.py', 'door26_tasks.py',
         'run_door26_gpu_bench.py', 'verify_door26_exact.py', 'test_door26.py',
         '../door23_shtuka_stage2_real_lm_mqar/door23_data.py',
         '../door23_shtuka_stage2_real_lm_mqar/door23_meter.py',
         '../door23_shtuka_stage2_real_lm_mqar/shtuka_stage2_models.py',
         '../door8b_shtuka_reversible_gpu/run_door8b_gpu_bench.py',
         '../door8b_shtuka_reversible_gpu/shtuka_logdet_su2_layer.py')
GATES = ('KG-1', 'KG-2', 'KG-3', 'KG-4', 'KG-5')


def seal(root=ROOT):
    hashes = {f:digest((root/f).read_bytes()) for f in FILES}
    raw = ''.join(f'{h}  {f}\n' for f,h in hashes.items()).encode()
    require((root/'PREREG_SHA256SUMS').read_bytes() == raw, 'preregistration checksum mismatch')
    return {**hashes, 'PREREG_SHA256SUMS':digest(raw)}


def atomic(path, data):
    raw = (json.dumps(data, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()
    path.parent.mkdir(exist_ok=True, parents=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix='.door26-')
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        Path(tmp).unlink(missing_ok=True)


class Session(Run):
    def check(self):
        super().check()
        if self.gpu:
            require(now()-self.start < 525., 'Door 26 deadline')


def resources_ok(d):
    r = d['resources']
    samples = r['raw_s_w_bytes']
    require(len(samples) >= 5 and all(0 < w < 1000 and 0 < b < LIMIT for _,w,b in samples)
            and all(x[0] < y[0] for x,y in zip(samples, samples[1:])), 'invalid telemetry')
    total = energy(samples, samples[0][0], samples[-1][0], r['tokens'])
    require(all(r[k] == v for k,v in total.items()), 'suite energy mismatch')
    return (d['gpu'] in DEVICES and r['power_source'] == 'nvidia-smi' and
            r['exit_allocated_bytes'] == 0 and 0 < r['suite_wall_s'] < 540 and
            0 < r['peak_allocated_bytes'] <= r['peak_reserved_bytes'] < LIMIT and
            max(s[2] for s in samples) == r['peak_sampled_board_bytes'] < LIMIT)


def gpu_checks(run):
    scan = oracle.parity(gpu=True)
    models = oracle.model_checks('cuda')
    run.tokens += len(oracle.CASES)*sum(oracle.LENGTHS)*2
    run.sync()
    run.check()
    high = scan['maxima']
    passed = (models['passed'] and high['leak'] == 0 and high['forward'] < 1e-4 and
              max(high['da'], high['db']) < 1e-3)
    return dict(scan=scan, models=models, passed=passed, strict_1e_minus_4=passed and scan['passed'])


def decide(d, gpu, check_only):
    if gpu:
        clean = resources_ok(d)
        preflight = d['gpu_preflight']
        if check_only or not preflight['passed']:
            d['gates'] = dict.fromkeys(GATES, 'NOT_RUN')
            d['gates']['KG-1'] = 'PASS' if preflight['passed'] else 'KILL'
            d['verdict'] = ('GPU_SELF_TEST_PASS' if clean and preflight['strict_1e_minus_4']
                            else 'GPU_SELF_TEST_FAIL') if check_only else 'KILL'
            return
    tasks.check_grid(d, gpu)
    lm = tasks.lm_compare(d['lm'])
    d['comparisons'] = dict(**lm, pure_over_rope=None)
    if not gpu:
        d.update(verdict='CPU_SMOKE_ONLY', gates=dict.fromkeys(GATES, 'UNMEASURED_CPU'))
        return
    ratios = tasks.speed_ratios(d['speed'])
    d['comparisons']['pure_over_rope'] = ratios
    values = (d['oracle']['passed'] and preflight['passed'], tasks.speed_pass(ratios),
              bool(lm['satisfying_arms']), tasks.group_pass(d['groups']['S4']), clean)
    d['gates'] = {g:'PASS' if ok else 'KILL' for g,ok in zip(GATES, values, strict=True)}
    d['stage2b_pass'] = all(values)
    d['pure_all_gates'] = all(values) and PURE in lm['satisfying_arms']
    d['verdict'] = 'PASS' if all(values) else 'KILL'


def experiment(d, gpu, check_only=False):
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('highest')
    torch.use_deterministic_algorithms(not gpu)
    d['sha256'] = seal()
    d['architectures'] = architecture_table()
    d['oracle'] = oracle.verify()
    require(d['oracle']['passed'], 'CPU oracle failed')
    run = Session(gpu, START)
    try:
        d['gpu'] = run.meter.name if gpu else None
        d['gpu_preflight'] = gpu_checks(run) if gpu else None
        if not check_only and (not gpu or d['gpu_preflight']['passed']):
            train, val, d['data'] = corpus()
            val = (val if gpu else val[:2]).long().to(run.device)
            d['speed'] = tasks.speed_task(run, val)
            d['lm'] = tasks.lm_task(run, train, val)
            del train, val
            d['groups'] = {'S4':tasks.group_task(run, tasks.S4Words()),
                           'door8b_binary_tetrahedral':tasks.group_task(run, tasks.Words())}
        gc.collect()
        d['resources'] = run.finish()
    finally:
        if run.meter is not None and run.meter.worker.is_alive():
            run.meter.close()
    require(d['sha256'] == seal(), 'changed source during execution')
    decide(d, gpu, check_only)


def arguments(argv):
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--device', choices=('cpu','cuda'))
    parser.add_argument('--smoke', action='store_true')
    parser.add_argument('--check-triton-on-gpu', action='store_true')
    args = parser.parse_args(argv)
    if args.check_triton_on_gpu and args.device is None:
        args.device = 'cuda'
    if not ((args.device == 'cpu' and args.smoke and not args.check_triton_on_gpu)
            or (args.device == 'cuda' and not args.smoke)):
        parser.error('use --device cpu --smoke, --device cuda or --check-triton-on-gpu')
    return args


def main():
    args = arguments(sys.argv[1:])
    gpu, check = args.device == 'cuda', args.check_triton_on_gpu
    path = (ROOT/'gpu' if gpu else ROOT)/('TRITON_CHECK.json' if check else 'STAGE1_VERDICT.json')
    d = dict(verdict='INCOMPLETE', stage2b_pass=False, pure_all_gates=False, device=args.device,
             smoke=args.smoke, check_only=check, torch=str(torch.__version__),
             triton=triton.__version__, pyarrow=pyarrow.__version__, python=sys.version.split()[0])
    if gpu and not check:
        path.parent.mkdir(exist_ok=True)
        # Exclusive reservation preserves even a failed or interrupted first GPU receipt.
        path.touch(exist_ok=False)
    atomic(path, d)
    try:
        experiment(d, gpu, check)
        atomic(path, d)
        print(json.dumps({k:d[k] for k in ('verdict','stage2b_pass','pure_all_gates','gates')},
                         sort_keys=True, allow_nan=False))
        return 0 if d['verdict'] in ('PASS', 'CPU_SMOKE_ONLY', 'GPU_SELF_TEST_PASS') else 1
    except Exception as exc:
        traceback.print_exc()
        d.update(verdict='INVALID', stage2b_pass=False, pure_all_gates=False, error=repr(exc))
        try:
            atomic(path, d)
        except (ValueError, TypeError):
            atomic(path, dict(verdict='INVALID', stage2b_pass=False, error=repr(exc)))
        return 2


if __name__ == '__main__':
    sys.exit(main())
