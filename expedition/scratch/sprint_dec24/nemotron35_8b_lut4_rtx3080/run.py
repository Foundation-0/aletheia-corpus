"""Offline, serial reproduction. Run with the GPU venv's python3 -I -B after hf download."""
import os, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
home=Path.home()
python=str(home/'.venvs/aletheia-gpu/bin/python3')
env=dict(os.environ,HF_HUB_OFFLINE='1',OMP_NUM_THREADS='4',MKL_NUM_THREADS='4',OPENBLAS_NUM_THREADS='4',
    CUDA_VISIBLE_DEVICES='0',PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',TOKENIZERS_PARALLELISM='false',
    PYTORCH_CUDA_ALLOC_CONF='expandable_segments:True',TRITON_DEFAULT_FP_FUSION='1')
os.environ.update(env)
from common import SRC,ROOT,WORK,INDEX,check,save,read,rt
from protocol import dataset
stages=[('build','both'),('evaluate','bf16'),('evaluate','lut4'),('evaluate','rtn4'),('bench','lut4'),
        ('smoke','lut4'),('bench','rtn4'),('run_tensor_xray','all'),('bench','bf16')]

def invoke(script,*args):
    subprocess.run([python,'-I','-B',str(here/script),*args],env=env,check=True,timeout=480)
def guarded(cmd,arm):
    invocation=[python,'-I','-B',str(here.parents[2]/'scripts/host_resource_guard.py'),'--exec','--min-mem-gib','12',
                '--require-gpu-idle','--timeout-seconds','1800','--',python,'-I','-B','-u',str(here/'launch.py'),cmd,arm]
    print('Starting',cmd,arm,flush=True)
    subprocess.run(invocation,env=env,check=True,timeout=1830)
    print(subprocess.check_output(['nvidia-smi','--query-gpu=memory.used,utilization.gpu','--format=csv,noheader'],timeout=10,text=True))
if __name__=='__main__':
    check(sys.flags.isolated and sys.dont_write_bytecode and os.path.samefile(python,sys.executable),'python environment')
    check(not (ROOT/'SHA256SUMS').exists(),'existing seal')
    check(all((SRC/n).is_file() for n in INDEX.values()),'incomplete snapshot')
    WORK.mkdir(parents=True,exist_ok=True)
    if len(sys.argv)==1:
        check(set(ROOT.iterdir())=={WORK} and not any(WORK.iterdir()),'use explicit phase for existing unsealed build')
        if not (here/'baseline_inventory.json').exists(): invoke('audit.py','baseline')
        _,p=dataset(rt.architecture(SRC,'cpu')._get_decision_tokenizer())
        if (here/'eval_plan.json').is_file(): check(read(here/'eval_plan.json')==p,'plan drift')
        else: save(here/'eval_plan.json',p)
        for cmd,arm in stages: guarded(cmd,arm)
        invoke('stage.py','prepare')
        invoke('stage.py','clean')
        invoke('stage.py','seal')
        invoke('verify.py')
        invoke('audit.py','check')
    else:
        for task in sys.argv[1:]:
            cmd,arm=task.split('/')
            check((cmd,arm) in stages,'unknown task')
            guarded(cmd,arm)
