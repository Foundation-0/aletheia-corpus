"""Run a sealed Door 23 experiment. No CUDA entry from CPU smoke."""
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
os.environ.update(HF_HUB_OFFLINE='1', HF_DATASETS_OFFLINE='1', CUBLAS_WORKSPACE_CONFIG=':4096:8')
if __name__ == '__main__' and not ('cuda' in sys.argv or '--device=cuda' in sys.argv):
    os.environ['CUDA_VISIBLE_DEVICES'] = ''
sys.path.insert(0,str(ROOT))

import torch
import pyarrow
from door23_data import corpus, digest, require
from shtuka_stage2_models import architecture_table
from verify_door23_exact import verify
from door23_tasks import task_a, task_b, task_c
from door23_meter import Run
from door23_decisions import compare

FILES = ('PREREG_DOOR23_STAGE2.md', 'shtuka_stage2_models.py', 'door23_data.py',
         'door23_tasks.py', 'door23_meter.py', 'door23_decisions.py', 'verify_door23_exact.py',
         'run_door23_gpu_bench.py', 'test_door23.py')


def seal(root=ROOT):
    hashes = {f:digest((root/f).read_bytes()) for f in FILES}
    manifest = ''.join(f'{h}  {f}\n' for f,h in hashes.items()).encode()
    require(manifest == (root/'PREREG_SHA256SUMS').read_bytes(), 'preregistration checksum mismatch')
    return {**hashes, 'PREREG_SHA256SUMS':digest(manifest)}


def atomic(path, data):
    raw = (json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    fd,name = tempfile.mkstemp(dir=path.parent,prefix='.door23-')
    try:
        with os.fdopen(fd,'wb') as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(name,path)
        folder = os.open(path.parent,os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(folder)
        finally:
            os.close(folder)
    finally:
        Path(name).unlink(missing_ok=True)


def experiment(d, gpu):
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('highest')
    torch.use_deterministic_algorithms(not gpu)
    d['sha256'] = seal()
    d['architectures'] = architecture_table()
    train,val,d['data'] = corpus()
    run = Run(gpu,START)
    try:
        d['gpu'] = run.meter.name if gpu else None
        d['oracle'] = verify(run.device)
        val = (val if gpu else val[:2]).long().to(run.device)
        d['A'] = task_a(run,train,val)
        run.check()
        d['B'] = task_b(run)
        run.check()
        d['C'] = task_c(run,train,val)
        del val
        gc.collect()
        d['resources'] = run.finish()
    finally:
        if run.meter is not None and run.meter.worker.is_alive():
            run.meter.close()
    require(d['sha256'] == seal(), 'source change during execution')
    compare(d,gpu)
    if not gpu:
        require(d['oracle']['pass'], 'failed CPU oracle')


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--device', choices=('cpu','cuda'), required=True)
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    gpu = args.device == 'cuda'
    if gpu == args.smoke:
        parser.error('use --device cpu --smoke or --device cuda')
    path = (ROOT/'gpu' if gpu else ROOT)/'STAGE1_VERDICT.json'
    d = dict(verdict='INCOMPLETE',stage2_pass=False,device=args.device,smoke=args.smoke,
             torch=str(torch.__version__),pyarrow=pyarrow.__version__,python=sys.version.split()[0])
    atomic(path,d)
    try:
        experiment(d,gpu)
        atomic(path,d)
        print(json.dumps({k:d[k] for k in ('verdict','stage2_pass','gates','architectures')},
                         sort_keys=True,allow_nan=False))
        return 0 if not gpu or d['stage2_pass'] else 1
    except Exception as exc:
        traceback.print_exc()
        d.update(verdict='INVALID',stage2_pass=False,error=repr(exc))
        try:
            atomic(path,d)
        except (ValueError,TypeError):
            atomic(path,dict(verdict='INVALID',stage2_pass=False,error=repr(exc)))
        return 2


if __name__ == '__main__':
    sys.exit(main())
