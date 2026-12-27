from common import *
from teacher import reference
from gemma4_lut4 import diagonal,expand

def perturb(ck,seeds,lut,path,idx):
    def apply(layer,args,out):
        q=ck.get_tensor(path+'.qindices_u4').cuda()
        sc=ck.get_tensor(path+'.scales_f16').cuda()
        d=diagonal(sc.shape[1]*64,seeds[path],'cuda')
        w=expand(q,sc,d,lut,torch.bfloat16)
        out[idx].copy_(F.linear(args[0][idx],w))
        return out
    return apply

def run(s,mode):
    ids,info=corpus('validation',tokenizer())
    validation=read('validation.json')
    check(info==validation['corpus'],'validation split')
    names=validation['active']
    m=reference()
    cfg=read(TMP/'A/config.json')['lut4_config']
    seeds=cfg['diagonal_seeds']
    ck=safe_open(TMP/'A/model.safetensors',framework='pt')
    lut=ck.get_tensor('lut4.levels').cuda()
    rows={}
    # One untouched example accompanies all perturbed examples in each forward.
    x=torch.tensor([[2]+ids[:127]],device='cuda').repeat(11,1)
    def logs(h):
        return capped(m.lm_head,h).float().log_softmax(-1)
    def kl(logp,h):
        q=logs(h)
        return (logp.exp()*(logp-q)).sum(dtype=torch.float64).item()/128
    for i in range(0,len(names),10):
        group=names[i:i+10]
        hooks=[m.get_submodule(p).register_forward_hook(perturb(ck,seeds,lut,p,j+1)) for j,p in enumerate(group)]
        h=m.model(input_ids=x,use_cache=False).last_hidden_state
        for hh in hooks: hh.remove()
        if i==0: ref=h[0].clone()
        check(torch.equal(h[0],ref),'control reference')
        if len(group)<10: check(torch.equal(h[-1],ref),'unmodified lane')
        lp=logs(h[0])
        for j,p in enumerate(group):
            count=math.prod(ck.get_slice(p+'.qindices_u4').get_shape())*2
            v=kl(lp,h[j+1])
            rows[p]=dict(kl=v,parameters=count,score=v/math.sqrt(count))
        del lp,h
        print(i,group[0],rows[group[0]],torch.cuda.max_memory_allocated()/2**20)
    budget=1750000000
    pins=[]
    for path in sorted(rows,key=lambda p:-rows[p]['score']):
        if rows[path]['parameters']<=budget:
            budget-=rows[path]['parameters']
            pins.append(path)
    save('sensitivity.json',dict(validation=info,positions=128,method=read('protocol_v3.json')['protection'],
                                 protected=pins,remaining=budget,rows=rows))
    print(len(pins),budget,pins[:12])
