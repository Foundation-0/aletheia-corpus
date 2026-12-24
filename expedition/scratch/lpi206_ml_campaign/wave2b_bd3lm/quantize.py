import sys,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def collect(m,cal,grams):
    def hook(name):
        def record(layer,args):
            x=args[0].reshape(-1,args[0].size(-1)).float()
            if name not in grams:
                grams[name]=x.T@x
            else:
                grams[name].addmm_(x.T,x)
        return record
    hooks=[v.register_forward_pre_hook(hook(n+'.weight')) for n,v in m.named_modules() if n.endswith(('q_proj','o_proj','gate_proj','down_proj'))]
    inputs=[]
    try:
        for s,g in cal:
            x=torch.tensor(prompt(s)+[mask]*32)
            p=torch.arange(len(x)-32,len(x))
            inputs.append((x,p,forward(m,x,p)))
            y=torch.tensor(prompt(s)+tok.encode(g)+[eos])
            forward(m,y,torch.tensor([len(y)-1]))
    finally:
        for h in hooks:
            h.remove()
    return inputs
def profile(m,grams,inputs):
    rows=[]
    for i,l in enumerate(m.model.layers):
        v=grams[f'model.layers.{i}.mlp.down_proj.weight'].diagonal()
        originals=[]
        for n,p in l.named_parameters():
            if p.ndim==2:
                originals.append((p,p.data))
                p.data=unpack(*fit4(p,grams[(f'model.layers.{i}.'+n).replace('k_proj','q_proj').replace('v_proj','q_proj').replace('up_proj','gate_proj')].diagonal()))
        require(len(originals)==7,'layer matrices')
        scores=torch.cat([kl(z,forward(m,x,p)) for x,p,z in inputs])
        for p,w in originals:
            p.data=w
        r=dict(layer=i,energy=float(v.topk(31).values.sum()/v.sum()),ratio=float((v.max()/v.median()).sqrt()),kl=float(scores.mean()),sites=scores.tolist())
        rows.append(r)
        print(r['layer'],r['energy'],r['ratio'],r['kl'],flush=True)
    vb=sorted(range(28),key=lambda i:(-rows[i]['kl'],i))[:10]
    rand=random.Random(2102).sample(range(28),10)
    result=dict(rows=rows,vb=vb,rand=rand)
    dump('layers.json',result)
    return result
def make(m,grams,profile,arm):
    weights={}
    protected=profile['rand' if arm=='RandProt-Q4' else 'vb']
    for name,p in m.named_parameters():
        if p.ndim==1:
            weights[name]=p.bfloat16().contiguous()
            continue
        if name=='model.embed_tokens.weight' or int(name.split('.')[2]) in protected:
            c,s=fit8(p)
        elif arm=='RandProt-Q4':
            c,s=rtn(p)
        else:
            key=name.replace('k_proj','q_proj').replace('v_proj','q_proj').replace('up_proj','gate_proj')
            H=grams[key]
            w=p
            if arm=='H128-PCWSC-VB':
                H=hadamard(hadamard(H).T.contiguous()).T.contiguous()
                w=hadamard(w)
            c,s=gptq(w,H)
        weights[name]=c.contiguous()
        weights[name+'.scale']=s.contiguous()
        if name.endswith('down_proj.weight'):
            print(arm,name,flush=True)
    dest=quant_path(arm)
    save_file(weights,dest,metadata={'format':'signed q4 g32 or q8 g128, fp16 scales, bf16 norms'})
    with dest.open('rb') as f:
        sha=hashlib.file_digest(f,'sha256').hexdigest()
    info=dict(bytes=dest.stat().st_size,payload=sum(t.nbytes for t in weights.values()),sha256=sha)
    dump('size_'+arm+'.json',info)
    print(arm,info,flush=True)
if __name__=='__main__':
    with torch.inference_mode():
        m=ref()
        grams={}
        inputs=collect(m,read('suite.json')['cal'],grams)
        result=profile(m,grams,inputs) if not (D/'layers.json').exists() else read('layers.json')
        if len(sys.argv)>1:
            collect(m,read('data.json')['extra_cal'],grams)
            make(m,grams,result,sys.argv[1])
