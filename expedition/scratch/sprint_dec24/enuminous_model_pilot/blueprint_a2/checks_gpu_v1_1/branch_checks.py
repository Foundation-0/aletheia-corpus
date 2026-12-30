"""CPU-only regression tests for failure paths and worker transport."""
import contextlib
import io
import json
import math
import os
from pathlib import Path
import sys
from types import SimpleNamespace
from unittest.mock import patch,Mock
here = Path(__file__).resolve().parents[1]
sys.path[:0]=[str(here),str(here/"checks_gpu_v1_1")]
with contextlib.redirect_stdout(io.StringIO()):
    import audit
import pilot_a2_stage1_v1_1 as p
import zoo_replay_a2_v1_1 as z

p.require(os.environ["CUDA_VISIBLE_DEVICES"]=="", "must run on CPU")
p.check_packages()
p.require(p.ROOT==Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1") and z.p is p, "imports")
report = {}
for module,old,new,error in [
    (audit.pilot,"validate_peak(peak)\n    return peak","missing_peak(peak)\n    return peak",NameError),
    (audit.zoo,"p.validate_peak(","p.missing_peak(",AttributeError),
    (audit.pilot,"gpu_peak(torch)\n    del model","gpu_peak()\n    del model",TypeError),
    (audit.zoo,"p.validate_peak(","p.validate_peak(0,",TypeError),
    (audit.pilot,'    torch.cuda.synchronize()', '    assert torch.cuda.synchronize()',ValueError)]:
    code = Path(audit.__file__).read_text()
    source = audit.sources[module].replace(old,new)
    if source==audit.sources[module]:
        raise ValueError(old)
    code=code.replace("trees = {",f"sources[{module!r}] = {source!r}\ntrees = {{",1)
    try:
        exec(compile(code,"<mutant>","exec"),{"__file__":audit.__file__})
    except error as exc:
        report[new.strip()] = str(exc)
    else:
        raise ValueError("missed negative control")
cuda = Mock()
gpu = SimpleNamespace(cuda=cuda)
limit = p.GATE["max_peak_reserved_gib"]
cuda.max_memory_reserved.return_value = int(limit*2**30)
p.require(p.gpu_peak(gpu)==limit,"boundary")
for value in (0,-1,math.inf,math.nan,limit*2**30+1):
    cuda.max_memory_reserved.return_value = value
    try:
        p.gpu_peak(gpu)
    except ValueError as e:
        p.require(str(e)=="VRAM gate","wrong error")
    else:
        raise ValueError(value)
p.require(cuda.synchronize.call_count==6,"sync")
for fn,args in [(p.configure_gpu,()),(p.stage1,())]:
    try:
        fn(*args)
    except ValueError as exc:
        p.require("CUDA" in str(exc) or "GPU" in str(exc),"visibility guard")
    else:
        raise ValueError("CUDA visibility")
# No files, model or data used in these worker dispatch checks.
for mode,fn in [(["--fit-worker"],p.fit_worker),(["--capture-study","gsm"],p.capture_study),
                (["--replay-worker"],z.replay_measured)]:
    def noisy(*args,**kwargs):
        print("[ERROR] library stdout")
        return {"ok":True}
    stdout = io.StringIO()
    with patch.object(sys,"argv",["pilot",*mode]), patch.object(sys.modules[fn.__module__],fn.__name__,noisy), \
            patch.object(p,"emit") as sink,contextlib.redirect_stdout(stdout):
        p.main()
        sink.assert_called_once_with(p.ROOT/"worker.json",{"ok":True})
        p.require(stdout.getvalue()=="[ERROR] library stdout\n","worker stdout")
print(json.dumps(dict(status="PASS",mutations_rejected=report,peak_boundary_gib=limit,
                      invalid_peaks_rejected=5,noisy_worker_dispatches=3,cuda_hidden_guards=2),indent=2))
