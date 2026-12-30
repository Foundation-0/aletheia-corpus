"""Independent CPU forward check on the first complete frozen batch of each study."""
from pathlib import Path
import json, os, sys, time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
os.environ["TOKENIZERS_PARALLELISM"]="false"
import torch
from safetensors.torch import load_file
import stage1_runtime_v1_1 as rt
import pilot_c_stage1_v1_1 as p

@torch.inference_mode()
def probe():
    p.require(os.environ['CUDA_VISIBLE_DEVICES']=='','CPU only')
    rt.set_runtime('cpu')
    frozen,vecs=rt.read_run()
    vecs[rt.FIXED]=frozen['fixed_angles']
    base=p.model_pins(full=True)
    model=rt.teacher(base,'cpu')
    proj=rt.Projections(model)
    data={}
    for name,spec in p.CFG['studies'].items():
        tokens=rt.tokenize(base,p.study_rows(name))[:p.CFG['evaluation']['batch_size']]
        tests=list(rt.batches(model,tokens,'cpu'))
        gpu=json.loads((p.ROOT/(name+'.json')).read_bytes())
        p.require([x['tokens'] for x in gpu['rows'][:len(tokens)]]==list(map(len,tokens)),'token drift')
        start=time.monotonic()
        refs=rt.references(model,tests)
        print('CPU teacher',name,time.monotonic()-start,flush=True,file=sys.stderr)
        data[name]=(tests,refs,gpu)
    result={}
    for arm,angles in vecs.items():
        path=p.ROOT/(arm+'.safetensors')
        proj.activate(proj.implementation(load_file(str(path)),angles,check_fiber=True))
        scores,logits={},{}
        for name,(tests,refs,gpu) in data.items():
            logits[name]=[]
            scores[name]=rt.metrics(model,tests,refs,True,capture=logits[name])
        proj.restore()
        proj.activate(proj.implementation(load_file(str(path)),angles,permuted=True))
        for name,(tests,refs,gpu) in data.items():
            repeated=rt.metrics(model,tests,refs,True,compare=iter(logits[name]))
            p.require(p.canonical(scores[name])==p.canonical(repeated),'CPU S16 loss drift')
            original=gpu[rt.FIXED] if arm==rt.FIXED else [r['arms'][arm] for r in gpu['rows']]
            values=[dict(index=gpu['rows'][i]['index'],cpu=row,
                         cpu_minus_gpu={k:row[k]-original[i][k] for k in ('kl','nll')})
                    for i,row in enumerate(scores[name])]
            result.setdefault(name,{})[arm]=values
        proj.restore()
        print('CPU arm',arm,flush=True,file=sys.stderr)
    return dict(rows=result,max_abs_diff=0.0,bitwise_s16_logits=True,kl_nll_exact=True,
                cpu_gpu_max_abs={k:max(abs(r['cpu_minus_gpu'][k]) for study in result.values()
                                           for rows in study.values() for r in rows) for k in ('kl','nll')})
print(p.canonical(probe()))
