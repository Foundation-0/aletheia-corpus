"""W18-A3 full E2/E3 experiment. All output measures are empirical CPU FP32.

Runs both pinned checkpoints once, under an externally supplied resource guard.
The output is written only after all conditions complete; timings are excluded.
"""
import ast
import gc
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import sys

os.environ.update(MKL_CBWR='COMPATIBLE', MKL_DYNAMIC='FALSE', OMP_DYNAMIC='FALSE',
                  OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='6', MKL_NUM_THREADS='6')
import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent.parent
HUB = Path.home()/'.cache/huggingface/hub'
PATHS = {
 'B': HUB/'models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323',
 'I': HUB/'models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306',
}
ALPHAS = (0.65,0.70,0.75,0.80,0.85,0.90,0.95,1.0)
STATE = None

def checkpoint():
    """Persist explicitly incomplete progress even if the external guard kills us."""
    path = ROOT/'w18a3_results.json'
    temp = path.with_suffix('.json.tmp')
    temp.write_text(json.dumps(STATE,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
    temp.replace(path)
# Original passages authored for this experiment; calibration never appears in test.
TEST = [
"A scheduler holds runnable tasks in a queue and transfers control when the current task yields. The queue policy can affect latency even when total work remains unchanged. Engineers inspect traces to understand which requests waited and which resources were already occupied. A trace is useful only when its clock and event labels are interpreted consistently across the components being observed.",
"A compiler translates a program through several intermediate representations before emitting machine instructions. Each representation exposes different opportunities for optimization while preserving the meaning of the source. A careful implementation also records enough information to relate generated code back to the original file, so a debugger can explain where an exception arose and which variables were visible.",
"A storage service writes a journal before changing durable state. After an interruption it can replay completed entries and discard incomplete work. The recovery procedure depends on the ordering guarantees of the underlying device, and testing it requires interruptions at many points in the write path. Monitoring should distinguish delayed persistence from failed persistence so that operators can respond appropriately.",
"A topological space records which subsets are considered open. Continuity can then be expressed through the inverse images of those sets, without assuming a distance function. This language provides a common setting for studying convergence and connectedness. Examples from geometry show why a property may survive continuous deformation even though lengths and angles do not remain fixed.",
"A proof by contradiction begins by assuming the negation of the desired statement and deriving an inconsistency. Its force depends on the validity of every step connecting the assumption to that inconsistency. An explanation should identify where each hypothesis is used, because a proof that silently relies on an extra condition may not establish the statement that was originally claimed.",
"In graph theory, a path describes a sequence of adjacent vertices. Connectivity concerns whether such a path exists between specified vertices, whereas a cut separates a graph into parts by removing selected edges. These concepts help explain network resilience. The usefulness of a definition often becomes clearer when examples and counterexamples are examined side by side.",
"A cell membrane separates the interior of a cell from its surroundings while allowing regulated exchange. Proteins embedded in the membrane can transport molecules, receive signals, or anchor structural components. Their activity depends on the local chemical environment. Researchers combine imaging with targeted interventions to distinguish correlation from mechanisms that actually influence cellular behavior.",
"A wave carries energy through a medium or a field while its local disturbance changes over time. When waves meet, their displacements can combine to produce interference. The observed pattern depends on the source, the geometry, and the boundary conditions. Measurements taken at different locations help reveal whether an apparent feature is stable or caused by a transient reflection.",
"Ecologists study how organisms interact with each other and with their physical environment. A change in habitat can affect food availability, shelter, and movement at the same time. Field observations are complemented by experiments when possible, since several competing explanations may fit the same pattern. Long term records reveal changes that a brief survey could easily overlook.",
"Historical archives preserve records created for many different purposes, including administration, commerce, and personal correspondence. Each source reflects the circumstances and priorities of its author. Historians compare independent accounts and attend to omissions before drawing conclusions. The survival of a document is itself a selective process, so the surviving record should not be mistaken for a complete account.",
"Markets coordinate exchanges among people who have different preferences and information. Prices can summarize some local conditions, but they do not reveal every cost imposed on others. Economists examine institutions and incentives as well as individual choices. When evidence comes from a particular setting, applying the conclusion elsewhere requires attention to differences in rules, behavior, and available alternatives.",
"A port city often develops through connections among merchants, workers, officials, and surrounding communities. Its buildings and records may show the movement of goods and ideas across long distances. The interpretation of those traces changes as new evidence becomes available. Local history can therefore illuminate wider political and economic change without treating every place as identical."
]
CAL = [
"A language implementation can represent scopes as linked environments. A lookup begins in the local environment and follows links until it finds the requested binding. Testing shadowing rules requires carefully chosen examples and a clear description of when an environment is created.",
"A scientist compares observations with a model and examines the remaining discrepancies. The comparison should account for measurement uncertainty and for assumptions made during collection. Unexpected patterns can motivate a revised experiment or a more precise description of the phenomenon.",
"A library preserves manuscripts under controlled conditions and documents their provenance. Conservators inspect damage before selecting materials for repair. Their notes allow later researchers to distinguish an original feature from a change introduced during conservation.",
"An ecosystem contains organisms that respond to seasonal conditions and to each other. A survey protocol records where observations were made and how effort varied. Repeated visits can reveal patterns that are obscured when the site is observed only briefly."
]

def require(ok, message):
    if not ok: raise RuntimeError(str(message))

def quant(w,bits,alpha=1.0):
    s=w.shape
    v=w.reshape(-1,128)
    lo=v.amin(1,keepdim=True); hi=v.amax(1,keepdim=True)
    mid=(lo+hi)*0.5; radius=(hi-lo)*0.5*alpha
    low=mid-radius; high=mid+radius
    scale=((high-low)/((1<<bits)-1)).clamp_min(1e-30)
    # Affine offset is a real-valued zero point; it exactly maps clipped endpoints.
    zp=-low/scale
    return ((v/scale+zp).round().clamp(0,(1<<bits)-1)-zp).mul(scale).reshape(s)

def definitions():
    out=[]
    def add(prefix,layers,gb,vb,down=False):
        out.append((prefix, {i:(gb,vb,4 if down else None) for i in layers}))
    late=range(24,28); mid=(6,11,15,19); all_=range(28)
    for g,v in ((3,3),(4,2),(2,4)): add(f'L24_27_G{g}_V{v}',late,g,v)
    out.append(('L24_27_SURG_G4_24_26_V4_25_27',{i:(4,2,None) if i%2==0 else (2,4,None) for i in late}))
    out.append(('L24_27_INV_V4_24_26_G4_25_27',{i:(2,4,None) if i%2==0 else (4,2,None) for i in late}))
    for g,v in ((4,4),(5,3),(3,5)): add(f'L24_27_G{g}_V{v}',late,g,v)
    for g,v in ((3,3),(4,2),(2,4)): add(f'MID4_G{g}_V{v}',mid,g,v)
    for g,v in ((3,3),(4,2),(2,4),(4,4),(5,3),(3,5)): add(f'ALL_G{g}_V{v}',all_,g,v)
    for g,v in ((4,4),(5,3),(3,5)): add(f'ALL_D4_G{g}_V{v}',all_,g,v,True)
    require(len(out)==20,'condition count')
    return out

def batch(tok, rows):
    return tok(rows, padding=True, return_tensors='pt', add_special_tokens=False)

def hidden(model, data):
    return model.model(**data, use_cache=False).last_hidden_state

def test_scores(model, data, ref=None):
    h=hidden(model,data)
    mask=data['attention_mask'][:,:-1].bool() & data['attention_mask'][:,1:].bool()
    h=h[:,:-1][mask]; labels=data['input_ids'][:,1:][mask]
    logps=[]; nll=0.; kl=0.; agree=0; n=len(labels)
    for start in range(0,n,32):
        logits=F.linear(h[start:start+32],model.lm_head.weight).float()
        lp=F.log_softmax(logits,dim=-1)
        idx=labels[start:start+32]
        nll+=float(-lp.gather(1,idx[:,None]).double().sum())
        if ref is None: logps.append(lp)
        else:
            rp=ref[start:start+len(lp)]
            kl+=float((rp.exp()*(rp-lp)).double().sum())
            agree+=int((rp.argmax(-1)==lp.argmax(-1)).sum())
    nll/=n
    result=dict(test_nll=nll,test_ppl=math.exp(nll),positions=n)
    if ref is None: return result,torch.cat(logps)
    result.update(test_kl_nats=kl/n,test_top1_agree=agree/n)
    return result,None

def arithmetic(model,data,targets,panels,ref=None):
    h=hidden(model,data); mask=data['attention_mask']
    # Right padding: last valid token is at length-1.
    h=h[torch.arange(len(h)),mask.sum(1)-1]
    top=[]; margins=[]
    for start in range(0,len(h),24):
        z=F.linear(h[start:start+24],model.lm_head.weight).float()
        truth=targets[start:start+len(z)]; idx=torch.arange(len(z))
        top.append(z.argmax(1)); true=z[idx,truth].clone(); z[idx,truth]=-torch.inf
        margins.append((true-z.max(1).values).double())
    top=torch.cat(top); margin=torch.cat(margins); hit=top==targets
    out=dict(accuracy=float(hit.double().mean()),correct=int(hit.sum()),n=len(hit),
             panel_accuracy={k:float(hit[ix].double().mean()) for k,ix in panels.items()},
             mean_margin=float(margin.mean()),mean_abs_margin_shift=float((margin-ref).abs().mean()) if ref is not None else 0.)
    return out,margin

def capture(model,data):
    sums=torch.zeros(8960,dtype=torch.float64); count=0
    def hook(_m,args):
        nonlocal count
        x=args[0][data['attention_mask'].bool()].double()
        sums.add_(x.square().sum(0)); count+=len(x)
    handle=model.model.layers[27].mlp.down_proj.register_forward_pre_hook(hook)
    try: hidden(model,data)
    finally: handle.remove()
    return (sums/count).sqrt().float()

def clipped(down,bits,gram,gain,xrms):
    names=('RTN_MAX','FROB_MSE','RAW_E_GRAM','GAIN_EGAMMA_GRAM','ACT_EGAMMA_CAL')
    chosen={k:[] for k in names}; matrices={k:torch.empty_like(down) for k in names}
    for b in range(70):
        original=down[:,b*128:(b+1)*128].contiguous(); candidates=[]; losses=[]
        for a in ALPHAS:
            q=quant(original,bits,a); d=original-q
            raw=gram@d; weighted=gain@d
            losses.append((float(d.square().sum()),float((d*raw).sum()),float((d*weighted).sum()),float(((d*weighted)*xrms[b*128:(b+1)*128].square()).sum())))
            candidates.append(q)
        for j,name in enumerate(names):
            k=7 if j==0 else min(range(8),key=lambda n:losses[n][j-1])
            chosen[name].append(ALPHAS[k]); matrices[name][:,b*128:(b+1)*128].copy_(candidates[k])
    diffs={f'{a}_vs_{b}':sum(x!=y for x,y in zip(chosen[a],chosen[b]))/70 for a in names[3:] for b in names[1:3]}
    return matrices,chosen,diffs

def run_model(name,w14):
    print('load',name,file=sys.stderr,flush=True)
    tokenizer=AutoTokenizer.from_pretrained(PATHS[name],local_files_only=True)
    tokenizer.padding_side='right'; tokenizer.pad_token=tokenizer.eos_token
    model=AutoModelForCausalLM.from_pretrained(PATHS[name],local_files_only=True,dtype=torch.float32,attn_implementation='eager').eval()
    require(len(model.model.layers)==28,'layer count')
    test=batch(tokenizer,TEST); calibration=batch(tokenizer,CAL)
    texts=w14.prompts(); rows=texts['D']+texts['W']
    require(len(rows)==142,'arithmetic panel')
    words=w14.p.WORDS; y=w14.p.Y
    ids_d=[tokenizer.encode(str(k),add_special_tokens=False)[0] for k in range(10)]
    ids_w=[tokenizer.encode(' '+word,add_special_tokens=False)[0] for word in words]
    targets=torch.tensor([ids_d[int(v)] for v in y]+[ids_w[int(v)] for v in y])
    for i,s in enumerate(rows):
        suffix=str(int(y[i%71])) if i<71 else ' '+words[int(y[i%71])]
        require(tokenizer.encode(s+suffix,add_special_tokens=False)==tokenizer.encode(s,add_special_tokens=False)+[int(targets[i])],('suffix',i))
    arith=batch(tokenizer,rows)
    panels={'D_ADD':slice(0,36),'D_SUB':slice(36,71),'W_ADD':slice(71,107),'W_SUB':slice(107,142)}
    prose0,reference=test_scores(model,test); arith0,margins=arithmetic(model,arith,targets,panels)
    prose0.update(test_kl_nats=0.,test_top1_agree=1.,delta_nll=0.)
    result={'FP32':dict(**prose0,arithmetic=arith0),'E2':{},'E3':{}}
    STATE['models'][name]=result
    checkpoint()
    xrms=capture(model,calibration)
    gram=model.model.embed_tokens.weight.T@model.model.embed_tokens.weight
    gamma=model.model.norm.weight; gg=gamma[:,None]*gram*gamma[None,:]
    # Snapshots in host memory ensure each mutation is restored without model reload.
    original={}
    for i,layer in enumerate(model.model.layers):
        for k in ('gate_proj','up_proj','down_proj'):
            original[(i,k)]=getattr(layer.mlp,k).weight.detach().clone()
    def evaluate():
        t,_=test_scores(model,test,reference); t['delta_nll']=t['test_nll']-prose0['test_nll']
        a,_=arithmetic(model,arith,targets,panels,margins); t['arithmetic']=a
        return t
    for label,allocation in definitions():
        print(name,label,file=sys.stderr,flush=True)
        changed=[]
        try:
            for i,(g,v,d) in allocation.items():
                for key,b in (('gate_proj',g),('up_proj',v),('down_proj',d)):
                    if b is not None:
                        w=getattr(model.model.layers[i].mlp,key).weight
                        w.copy_(quant(original[(i,key)],b)); changed.append((i,key))
            result['E2'][label]=evaluate()
            checkpoint()
        finally:
            for i,key in changed: getattr(model.model.layers[i].mlp,key).weight.copy_(original[(i,key)])
    w=model.model.layers[27].mlp.down_proj.weight
    for bits in (3,2):
        matrices,choices,diffs=clipped(original[(27,'down_proj')],bits,gram,gg,xrms)
        result['E3'][str(bits)]={'alpha':choices,'difference_fraction':diffs,'conditions':{}}
        try:
            for label,q in matrices.items():
                print(name,bits,label,file=sys.stderr,flush=True)
                w.copy_(q); result['E3'][str(bits)]['conditions'][label]=evaluate()
                checkpoint()
        finally: w.copy_(original[(27,'down_proj')])
    del model,original,gram,gg,reference
    gc.collect()
    return result

def main():
    global STATE
    require(sys.flags.isolated and sys.dont_write_bytecode,'requires -I -B')
    require(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','resource guard required')
    require(os.environ.get('CUDA_VISIBLE_DEVICES')=='' and os.environ.get('HF_HUB_OFFLINE')=='1','offline CPU required')
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))),'bare assert')
    torch.set_num_threads(6); torch.use_deterministic_algorithms(True); torch.manual_seed(2101601)
    # W17 sets interop threads and imports the precise W14 prompt generator.
    spec=importlib.util.spec_from_file_location('w17',SCRIPT.with_name('probe_w17a_value27_brake_peel9.py'))
    w17=importlib.util.module_from_spec(spec); spec.loader.exec_module(w17)
    require(torch.get_num_interop_threads()==1,'interop threads')
    STATE=dict(status='INCOMPLETE',script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),test_passages=TEST,calibration_passages=CAL,alphas=ALPHAS,models={})
    with torch.inference_mode():
        for name in ('B','I'): STATE['models'][name]=run_model(name,w17.w14)
    STATE['status']='COMPLETE'
    checkpoint()

if __name__=='__main__': main()
