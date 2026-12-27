import sys,os,hashlib,json,math,gc,subprocess,time
from pathlib import Path
base=Path(__file__).resolve().parent
tmp=Path('/tmp/lut4_inversion_bench')
tag=sys.argv[1]
spark=tag=='spark'
gemma=tag=='gemma'
src=base.parent/({'spark':'spark_x26','gemma':'gemma4_e4b','qwen':'qwen35_9b'}[tag]+'_v2_release')
sys.path[:0]=[str(base),str(src)]
if spark:
    import eval_spark_x26_v2 as ev
    rt=ev.sp
    dest=ev.ROOT/ev.TIERS[1]
    sys.path.append(str(base.parent/'gemma4_e4b_v2_release'))
    tok=rt.local_tokenizer(dest)
    import protocol
    enc=lambda t:[0]+tok.encode(t,add_special_tokens=False).ids
    p=dict(prompt_ids=[enc(t+'\n') for t in protocol.prompts],benchmark_ids=enc(protocol.benchmark),stop=[json.loads((dest/'config.json').read_text())['eos_token_id']],max_new_tokens=64)
    targets=sum([enc(t)[1:] for t in ev.CORPUS],[])
    from jinja2 import Environment
    template=Environment(trim_blocks=True,lstrip_blocks=True).from_string((dest/'chat_template.jinja').read_text())
    def chat_ids(msgs,gen):
        text=template.render(messages=msgs,add_generation_prompt=gen,enable_thinking=False)
        return tok.encode(text,add_special_tokens=False).ids
    p['prompt_ids']=[chat_ids([dict(role='user',content=t)],True) for t in protocol.prompts]
    p['chat_ids']=chat_ids(protocol.dialogue,False)
else:
    import evaluate as ev,protocol
    dest,rt=ev.DEST,ev.rt
    tok=ev.transformers.AutoTokenizer.from_pretrained(dest,local_files_only=True)
    p=json.loads((src/'protocol.json').read_text())
    targets=p['chat_ids'][1:]
    enc=lambda t:tok.encode(t,add_special_tokens=False)
import torch
import telemetry as tel
import pyarrow.parquet as pq
F=torch.nn.functional
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def save(path,obj):
    Path(path).write_text(json.dumps(obj,allow_nan=False)+'\n')
wt=next((Path.home()/'.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots').glob('*/wikitext-2-raw-v1/test*.parquet'))
wiki=enc('\n\n'.join(pq.ParquetFile(wt).read()['text'].to_pylist()[:90]))[:513]
if gemma: wiki=[2]+wiki[:-1]
check(len(wiki)==513,'wt')
def text_logits(m,ids):
    # Same release chunks without constructing a second double CPU softmax.
    if gemma:
        hs=m.model(input_ids=torch.tensor([ids[:-1]],device='cuda'),use_cache=False).last_hidden_state[0]
        cap=m.config.final_logit_softcapping
        return torch.cat([ev.checked(torch.tanh(m.lm_head(h)/cap)*cap).cpu() for h in hs.split(16)])
    hs=ev.hidden(m,ids[:-1],use=False).last_hidden_state[0]
    return torch.cat([ev.checked(m.lm_head(h)).cpu() for h in hs.split(16)])

def quality(m,arm):
    acts={}
    hooks=[]
    drift={}
    if tag!='qwen':
        def residual(i,out):
            h=out[0] if isinstance(out,tuple) else out
            drift.setdefault(i,[]).append(h.detach().float().square().sum().cpu().item())
        for i,layer in enumerate(m.layers if spark else m.model.layers):
            hooks.append(layer.register_forward_hook(lambda l,a,out,i=i:residual(i,out)))
    if arm=='bf' and tag!='qwen':
        def observe(k,x):
            acts.setdefault(k,[]).append(x.detach().flatten(0,-2).cpu().clone())
        for name,layer in m.named_modules():
            if isinstance(layer,torch.nn.Linear) and layer.out_features>32 and name!='lm_head':
                hooks.append(layer.register_forward_pre_hook(lambda l,a,k=name:observe(k,a[0])))
    if spark:
        score,rows=ev.score(m,tok)
        logits=torch.cat(rows)
    else:
        logits=text_logits(m,p['chat_ids'])
    for hook in hooks: hook.remove()
    if acts: torch.save({k:torch.cat(v) for k,v in acts.items()},tmp/(tag+'.acts'))
    def compare(key,y,labels):
        path=tmp/(tag+key+'.ref')
        if arm=='bf': torch.save(y,path)
        ref=torch.load(path,weights_only=True)
        metrics=[]
        for a,b,l in zip(ref.split(8),y.split(8),torch.tensor(labels).split(8),strict=True):
            a,b,l=a.cuda().double(),b.cuda().double(),l.cuda()
            u,v=a.log_softmax(-1),b.log_softmax(-1)
            row=torch.arange(len(l),device='cuda')
            gap=u[row,l]-v[row,l]
            kl=(u.exp()*(u-v)).sum(-1)
            metrics.append(torch.stack([-v[row,l],kl,gap-kl,(a.argmax(-1)==b.argmax(-1)).double(),(a-b).square().mean(-1)],1).cpu())
        z=torch.cat(metrics)
        nll,kl,align,top,mse=z.mean(0).tolist()
        out=dict(tokens=len(z),ppl=math.exp(nll),kl=kl,target_term=align,top=top*100,rmse=math.sqrt(mse),token_sha256=hashlib.sha256(json.dumps(labels).encode()).hexdigest(),nll_rows=z[:,0].tolist())
        print(tag,arm,key,{k:v for k,v in out.items() if k!='nll_rows'})
        return out
    result=dict(primary=compare('primary',logits,targets),residual_norm=[math.sqrt(sum(v)) for v in drift.values()])
    del logits
    if spark:
        ids=torch.tensor([p['chat_ids'][:-1]],device='cuda')
        h=m(input_ids=ids,use_cache=False).last_hidden_state[0]
        y=torch.cat([rt.project(m,c).cpu() for c in h.split(8)])
        result['chat']=compare('chat',y,p['chat_ids'][1:])
        result['receipt_sha256']=score['token_ids_sha256']
        check(result['receipt_sha256'].startswith('a23fbe31'),'receipt token mismatch')
        ids=torch.tensor([wiki[:-1]],device='cuda')
        h=m(input_ids=ids,use_cache=False).last_hidden_state[0]
        y=torch.cat([rt.project(m,c).cpu() for c in h.split(8)])
    else:
        y=text_logits(m,wiki)
    result['wt']=compare('wt',y,wiki[1:])
    return result
def test(m,arm,s,skip_window=False):
    answers=[]
    for i,ids in enumerate(p['prompt_ids']):
        if spark:
            tokens=ev.greedy(m,torch.tensor([ids],device='cuda'),64,m.config.eos_token_id)[0]
        else: tokens=ev.generate(m,ids,p)
        text=tok.decode(tokens,skip_special_tokens=True)
        ok=protocol.grade(i,text) and tokens[-1] in p['stop']
        answers.append(dict(text=text,passed=ok,ids=tokens))
        print(i+1,repr(text),ok)
    if skip_window: return dict(answers=answers)
    torch.cuda.empty_cache()
    if gemma:
        d=rt.ShortDecoder(m,len(p['benchmark_ids'])+128,arm!='bf')
        t=int(ev.checked(d.prefill(p['benchmark_ids'])).argmax())
    elif spark:
        def step(ids,past=None):
            o=m(input_ids=torch.tensor([ids],device='cuda'),past_key_values=past,use_cache=True)
            return int(ev.checked(rt.project(m,o.last_hidden_state[:,-1])).argmax()),o.past_key_values
        t,cache=step(p['benchmark_ids'])
    else: t,cache=ev.step(m,p['benchmark_ids'])
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    tokens=[]
    start=time.monotonic()
    for i in range(128):
        if gemma: t=int(ev.checked(d.step(t)).argmax())
        elif spark: t,cache=step([t],cache)
        else: t,cache=ev.step(m,[t],cache)
        tokens.append(t)
        if (i+1)%32==0: print(i+1,time.monotonic()-start)
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    tr=tuple(s.samples)
    tr=tr[max(i for i,x in enumerate(tr) if x.t<=start):next(i for i,x in enumerate(tr) if x.t>=end)+1]
    rep=tel.energy(tr,start,end,len(tokens),s.source)
    rep.update(window='128 greedy cache steps after first output',start=start,end=end,trace=tr,ids=tokens,tok_s=128/(end-start),peak_mib=max(x.memory_mib for x in tr),allocated_mib=torch.cuda.max_memory_allocated()/2**20)
    print(tag,arm,rep['tok_s'],rep['peak_mib'],rep['nvml_avg_power_w'])
    return dict(decode=rep,answers=answers)
def run(arm,s):
    m=ev.reference() if arm=='bf' else rt.load_packed(dest,'cuda')
    print('loaded',tag,arm)
    more={}
    if arm not in ['bf','ih']:
        from variants import change
        more=change(m,arm,tag,ev,rt,tmp)
    res=quality(m,arm)
    if gemma and os.getenv('BOS_RECHECK')=='1':
        prev=json.loads(Path(tag+'-'+arm+'.json').read_text())
        check(prev['primary']==res['primary'],'chat repeatability')
        res.update(decode=prev['decode'],answers=prev['answers'],wt_no_bos=prev['wt'])
    elif spark and os.getenv('CHAT_RECHECK')=='1':
        prev=json.loads(Path(tag+'-'+arm+'.json').read_text())
        check(prev['primary']==res['primary'] and prev['wt']==res['wt'],'repeatability')
        res.update(test(m,arm,s,True),decode=prev['decode'],raw_answers=prev['answers'])
    elif arm in ('bf','ih','DL3','DLM','HIM','HIL','HIG'): res.update(test(m,arm,s))
    return dict(**res,**more)
def main():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    uuid=subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=uuid','--format=csv,noheader'],text=True).strip()
    torch.set_float32_matmul_precision('highest')
    torch.manual_seed(20261226)
    with torch.inference_mode(),tel.Sampler(uuid) as s:
        for arm in sys.argv[2:]:
            res=run(arm,s)
            gc.collect()
            torch.cuda.synchronize()
            torch._C._cuda_clearCublasWorkspaces()
            torch.cuda.empty_cache()
            res['cleanup_bytes']=torch.cuda.memory_allocated()
            check(res['cleanup_bytes']==0,'teardown')
            save(tag+'-'+arm+'.json',res)
            print('cleanup_bytes',res['cleanup_bytes'])
if __name__=='__main__': main()
