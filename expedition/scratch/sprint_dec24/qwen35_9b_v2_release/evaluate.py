from common import *
sys.path.insert(0,str(DEST))
import qwen35_spheremap as rt
import transformers,time,gc
from telemetry import energy,Sample
from protocol import protocol,grade,repeated
from torch.nn import functional as F
def stream(layer):
    # Copy one block at a time. Never call .cpu() on a modified device layer.
    host=layer.state_dict()
    def up(module,args):
        module.load_state_dict({k:t.to('cuda',non_blocking=True) for k,t in host.items()},assign=True,strict=True)
    def drop(module,args,out):
        module.load_state_dict(host,assign=True,strict=True)
    layer.register_forward_pre_hook(up)
    layer.register_forward_hook(drop,always_call=True)
def reference():
    model=rt.architecture(BASE,'cuda')
    state={}
    for k,p in model.named_parameters():
        orig=k.replace('model.','model.language_model.',1)
        w=load(orig)
        check(w.shape==p.shape,orig)
        host=k.startswith('model.embed_tokens.') or (k.startswith('model.layers.') and int(k.split('.')[2])>=9)
        state[k]=w if host else w.cuda()
    model.load_state_dict(state,strict=True,assign=True)
    for layer in model.model.layers[9:]: stream(layer)
    return model.eval()
def hidden(model,ids,cache=None,use=True):
    x=torch.tensor([ids],device=model.model.embed_tokens.weight.device)
    emb=model.model.embed_tokens(x).cuda()
    return model.model(inputs_embeds=emb,cache=cache,use_cache=use)
def checked(x):
    check(torch.isfinite(x).all().item(),'nonfinite logits')
    return x
def corpus(model,p):
    ids=p['chat_ids']
    h=hidden(model,ids[:-1],use=False).last_hidden_state[0]
    rows=[checked(model.lm_head(chunk)).cpu() for chunk in h.split(16)]
    logits=torch.cat(rows)
    loss=F.cross_entropy(logits.double(),torch.tensor(ids[1:]),reduction='sum').item()
    return dict(tokens=len(ids)-1,nll_sum=loss,ppl=math.exp(loss/(len(ids)-1)),
                logits_sha256=hashlib.sha256(logits.view(torch.uint8).numpy()).hexdigest()),logits
def compare(ref,got):
    check(ref.shape==got.shape,'logits')
    kl=0.
    for a,b in zip(ref.split(8),got.split(8)):
        u,v=a.double().log_softmax(-1),b.double().log_softmax(-1)
        kl+=(u.exp()*(u-v)).sum().item()
    matches=int((ref.argmax(-1)==got.argmax(-1)).sum())
    return dict(top1=matches/len(ref),matches=matches,tokens=len(ref),kl_bf16_to_ih4_nats=kl/len(ref))
def step(model,ids,past=None):
    y=hidden(model,ids,past)
    a=checked(model.lm_head(y.last_hidden_state[:,-1,:]))
    return int(a.argmax(-1).item()),y.cache
def generate(model,ids,p):
    tokens=[]
    past=None
    for j in range(p['max_new_tokens']):
        t,past=step(model,ids if j==0 else [t],past)
        tokens.append(t)
        if t in p['stop']: break
    return tokens
def decode(model,p,s,tok):
    t,cache=step(model,p['benchmark_ids'])
    first=t
    tokens=[]
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    start=time.monotonic()
    for i in range(128):
        t,cache=step(model,[t],cache)
        tokens.append(t)
        if (i+1)%32==0: print(i+1,round(time.monotonic()-start,3))
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    trace=tuple(s.samples)
    lo=max(i for i,x in enumerate(trace) if x.t<=start)
    hi=next(i for i,x in enumerate(trace) if x.t>=end)
    trace=trace[lo:hi+1]
    report=energy(trace,start,end,128,s.source)
    report.update(window='128 consecutive M=1 greedy steps after prefill and first output, including full head, finite check and argmax, fixed length',
                  start=start,end=end,seconds=end-start,tok_s=128/(end-start),peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
                  peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,peak_nvml_mib=max(x.memory_mib for x in trace),
                  trace_columns=Sample._fields,trace=trace,token_ids=tokens,first_token=first,
                  text=tok.decode([first]+tokens),triple_repeat=repeated([first]+tokens))
    return report
def arm(name,s,mode,tok,p):
    check(name in ('bf16','ih4'),'arm')
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats()
    t0=time.monotonic()
    model=reference() if name=='bf16' else rt.load_packed(DEST,'cuda')
    print(name,'loaded',time.monotonic()-t0,torch.cuda.memory_allocated()/2**20)
    score,logits=corpus(model,p)
    print(name,score)
    examples={}
    for i,ids in enumerate(p['prompt_ids']):
        tokens=generate(model,ids,p)
        text=tok.decode(tokens,skip_special_tokens=True)
        examples[f'P{i+1}']=dict(token_ids=tokens,text=text,passed=grade(i,text) and tokens[-1] in p['stop'],
                                  triple_repeat=repeated(tokens),eos=tokens[-1] in p['stop'])
        print(name,i+1,repr(text),examples[f'P{i+1}']['passed'])
    pre_peak=torch.cuda.max_memory_allocated()/2**20
    report=decode(model,p,s,tok)
    out=dict(corpus=score,examples=examples,nan_logits=0,inf_logits=0,decode=report,
             total_peak_allocated_mib=max(pre_peak,report['peak_allocated_mib']))
    print(name,report['tok_s'],report['peak_nvml_mib'],report['triple_repeat'])
    save(name+'-'+mode+'.json',out)
    return logits
def run(s,mode):
    check(sha(DEST/'model.safetensors')==read(DEST/'quant_manifest.json')['model_sha256'],'pre-eval checkpoint')
    check(sha(DEST/'qwen35_spheremap.py')==read('parity-base.json')['runtime_sha256'],'runtime')
    tok=transformers.AutoTokenizer.from_pretrained(DEST,local_files_only=True)
    p=protocol(tok)
    check(p==read('protocol.json'),'protocol')
    q=arm('ih4',s,mode,tok,p)
    gc.collect()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    check(torch.cuda.memory_allocated()==0,'packed teardown')
    if mode=='base':
        ref=arm('bf16',s,mode,tok,p)
        summary=compare(ref,q)
        print(summary)
        save('comparison.json',summary)
