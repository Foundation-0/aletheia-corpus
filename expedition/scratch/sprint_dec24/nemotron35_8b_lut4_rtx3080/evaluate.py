from common import *
from protocol import dataset,inputs,set_causal
import numpy as np
import teacher

COLUMNS=['tokens','nll_sum','kl_sum','top1_matches','top5_set_matches','top5_shared','teacher_top1_in_top5']
def top(z):
    # Resolve ties at the fifth value by ascending token ID, also for quantised logits.
    cutoff=z.topk(5,dim=1).values[:,4:5]
    v=z.shape[1]
    key=v-torch.arange(v,device=z.device,dtype=torch.int32)
    rank=torch.where(z>cutoff,key+v,torch.where(z==cutoff,key,0))
    return rank.topk(5,dim=1).indices.sort(dim=1).values

def scores(z,ref,y):
    q=F.log_softmax(z.float(),dim=1)
    nll=-q.gather(1,y[:,None]).flatten()
    ones=torch.ones_like(nll,dtype=torch.float64)
    if ref is z:
        return torch.stack((ones,nll,ones*0,ones,ones,ones*5,ones),1)
    p=F.log_softmax(ref.float(),dim=1)
    kl=(p.exp()*(p-q)).sum(1,dtype=torch.float64)
    del q,p
    chosen=ref.argmax(1)
    a,b=top(ref),top(z)
    return torch.stack((ones,nll,kl,z.argmax(1)==chosen,(a==b).all(1),
        (a[:,:,None]==b[:,None,:]).sum((1,2)),(b==chosen[:,None]).any(1)),1)

def aggregate(rows):
    check(np.isfinite(rows).all(),'nonfinite')
    n,nll,kl,a,b,c,d=rows.sum(0)
    return dict(tokens=int(n),nll_sum=float(nll),ppl=math.exp(nll/n),kl_mean=float(kl/n),kl_median=float(np.median(rows[:,2])),
        top1_matches=int(a),top1_pct=100*a/n,top5_set_matches=int(b),top5_set_pct=100*b/n,
        top5_overlap_pct=20*c/n,teacher_top1_in_top5_pct=100*d/n)

def candidate(m,x,batch):
    for t in x.split(batch):
        yield m.model(input_ids=t.cuda(),use_cache=False).last_hidden_state

def quality(m,arm,ids,mode):
    set_causal(m,mode=='causal')
    is_ref=arm=='bf16'
    x,y=inputs(ids,mode)
    batch=4 if mode=='causal' else 32
    fn=WORK/(mode+'.bf16')
    if not is_ref:
        reference=torch.from_file(str(fn),size=len(y)*4096,dtype=torch.int16).view(torch.bfloat16).view(-1,4096)
        check(fn.stat().st_size==reference.nbytes,'teacher states')
    rows=[]
    at=0
    digest=hashlib.sha256()
    hidden=teacher.blocks(m,x,batch,mode) if is_ref else candidate(m,x,batch)
    if is_ref:
        hooks=teacher.stream(m)
        full=m.model(input_ids=x[:batch].cuda(),use_cache=False).last_hidden_state
        for h in hooks: h.remove()
    if mode=='causal':
        # Two equal prefixes with different futures must give identical prefix states.
        test=x[:2].clone()
        test[1,:256]=test[0,:256]
        if is_ref: hooks=teacher.stream(m)
        trial=m.model(input_ids=test.cuda(),use_cache=False).last_hidden_state
        check(torch.equal(trial[0,:256],trial[1,:256]),'future leak')
        if is_ref:
            for h in hooks: h.remove()
        del trial
    t0=time.monotonic()
    import contextlib
    with (fn.open('wb') if is_ref else contextlib.nullcontext()) as out:
        for j,states in enumerate(hidden):
            if is_ref and j==0:
                check(torch.equal(states,full),'layer-major vs complete BF16 forward')
                del full
            h=states[:,-1].contiguous() if mode=='masked' else states.flatten(0,1)[:len(y)-at]
            if is_ref: out.write(tbytes(h))
            scores_batch=[]
            for c in h.split(64):
                z=m.lm_head(c)
                z0=z if is_ref else m.lm_head(reference[at:at+len(c)].cuda())
                digest.update(tbytes(z0))
                scores_batch.append(scores(z,z0,y[at:at+len(c)].cuda()))
                at+=len(c)
                del z,z0
            rows.append(torch.cat(scores_batch).cpu().numpy())
            if j%16==0 or at==len(y):
                print(arm,mode,at,round(time.monotonic()-t0,1),'peak MiB',round(torch.cuda.max_memory_allocated()/2**20,1))
    check(at==len(y),'coverage')
    if not is_ref:
        ref=read(HERE/f'bf16-{mode}.json')
        check(digest.hexdigest()==ref['teacher_logits_sha256'],'BF16 logit replay')
    allrows=np.concatenate(rows)
    stride=512 if mode=='causal' else 1
    info=dict(teacher_logits_sha256=digest.hexdigest(),teacher_states_sha256=sha(fn),columns=COLUMNS,
          windows=[allrows[i:i+stride].sum(0).tolist() for i in range(0,len(y),stride)],
          summary=aggregate(allrows),first_512=aggregate(allrows[:512]),first_16384=aggregate(allrows[:16384]))
    save(HERE/f'{arm}-{mode}.json',info)
    print(arm,mode,info['summary'])
    torch.cuda.empty_cache()

def decisions(m,arm,p):
    set_causal(m,False)
    tok=m._get_decision_tokenizer()
    rows=[]
    for i,c in enumerate(p['cases']):
        batch,=m.prepare_decisions(c['request'],tokenizer=tok)
        z,=m.decide(**batch.model_inputs)
        check(torch.isfinite(z).all().item(),'decision')
        response=m.decode_decision([z],batch.questions)
        probs=z.double().softmax(-1)
        rows.append(dict(answer=response,option_logits=z.tolist(),probs=probs.tolist(),
                 predicted_index=int(z.argmax()),expected_index=c['expected_index'],
                 input_tokens=batch.model_inputs['input_ids'].numel(),
                 input_sha256=hashlib.sha256(tbytes(batch.model_inputs['input_ids'])).hexdigest()))
    result=dict(correct=sum(r['predicted_index']==r['expected_index'] for r in rows),rows=rows)
    print(arm,'decisions',result['correct'],[r['predicted_index'] for r in rows])
    save(HERE/f'{arm}-decisions.json',result)

def model(arm):
    if arm=='bf16': return teacher.base()
    check(arm in ('lut4','rtn4'),'arm')
    folder=ROOT if arm=='lut4' else RTN
    meta=read(ROOT/'quant_manifest.json')
    check(sha(HERE/'nemotron_lut4.py')==sha(ROOT/'nemotron_lut4.py')==meta['loader_sha256'],'loader')
    for name,expected in sorted(meta['model_sha256'].items()):
        if arm=='rtn4' and '00002-of' in name: expected=meta['rtn4_projection_sha256']
        check(sha(folder/name)==expected,'weights')
    return rt.load_packed(folder)

def run(s,arm):
    m=model(arm)
    ids,p=dataset(m._get_decision_tokenizer())
    check(p==read(HERE/'eval_plan.json'),'protocol')
    if arm=='bf16':
        save(ROOT/'eval_protocol.json',p)
        hooks=teacher.stream(m)
    else: check(p==read(ROOT/'eval_protocol.json'),'protocol drift')
    decisions(m,arm,p)
    if arm=='bf16':
        for hook in hooks: hook.remove()
    torch.cuda.empty_cache()
    quality(m,arm,ids,'masked')
    quality(m,arm,ids,'causal')
