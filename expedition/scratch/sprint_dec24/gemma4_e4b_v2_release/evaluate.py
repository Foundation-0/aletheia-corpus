from common import *
sys.path.insert(0,str(DEST))
import gemma4_spheremap as rt
import transformers,time,gc,subprocess,contextlib,threading
from telemetry import energy,Sample
from protocol import protocol,grade,repeated
from torch.nn import functional as F

class HostPLE(torch.nn.Module):
    def __init__(self,emb):
        super().__init__()
        self.weight=emb.weight
        self.register_buffer('scale',emb.embed_scale)
    def forward(self,idx):
        return F.embedding(idx.cpu(),self.weight).cuda()*self.scale

def stream(layer):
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
    for k,p in model.state_dict().items():
        if k=='lm_head.weight': continue
        orig=k.replace('model.','model.language_model.',1)
        w=load(orig)
        check(w.shape==p.shape,orig)
        if k.startswith('model.embed_tokens_per_layer.'): state[k]=w
        elif k.startswith('model.layers.') and int(k.split('.')[2])>=24: state[k]=w.pin_memory()
        else: state[k]=w.cuda()
    state['lm_head.weight']=state['model.embed_tokens.weight']
    model.load_state_dict(state,strict=True,assign=True)
    model.model.embed_tokens_per_layer=HostPLE(model.model.embed_tokens_per_layer)
    for layer in model.model.layers[24:]: stream(layer)
    check(model.lm_head.weight.data_ptr()==model.model.embed_tokens.weight.data_ptr(),'tied BF16')
    return model.eval()

def checked(x):
    check(torch.isfinite(x).all().item(),'nonfinite logits')
    return x

def corpus(model,p):
    ids=p['chat_ids']
    h=model.model(input_ids=torch.tensor([ids[:-1]],device='cuda'),use_cache=False).last_hidden_state[0]
    cap=model.config.final_logit_softcapping
    rows=[checked(torch.tanh(model.lm_head(chunk)/cap)*cap).cpu() for chunk in h.split(16)]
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
    y=model(input_ids=torch.tensor([ids],device='cuda'),cache=past,use_cache=True,logits_to_keep=1)
    return checked(y.logits[0,-1]),y.cache

def generate(model,ids,p):
    tokens=[]
    past=None
    for j in range(p['max_new_tokens']):
        logits,past=step(model,ids if j==0 else [t],past)
        t=int(logits.argmax())
        tokens.append(t)
        if t in p['stop']: break
    return tokens

def decode(model,p,s,tok,capture):
    ids=p['benchmark_ids']
    capacity=len(ids)+128
    expected=[]
    if capture:
        eager=rt.ShortDecoder(model,capacity)
        t=int(checked(eager.prefill(ids)).argmax())
        eager_first=t
        for _ in range(128):
            v=checked(eager.step(t))
            t=int(v.argmax())
            expected.append(v.cpu())
        del eager,v
    decoder=rt.ShortDecoder(model,capacity,capture)
    t=int(checked(decoder.prefill(ids)).argmax())
    first=t
    if capture: check(first==eager_first,'prefill')
    tokens=[]
    torch.cuda.synchronize()
    setup_peak=torch.cuda.max_memory_allocated()/2**20
    torch.cuda.reset_peak_memory_stats()
    start=time.monotonic()
    for i in range(128):
        t=int(checked(decoder.step(t)).argmax())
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
    report.update(setup_peak_mib=setup_peak,window='128 M=1 greedy steps after prefill and first output, CPU PLE, full capped head, finite check and argmax, fixed length',
                  start=start,end=end,seconds=end-start,tok_s=128/(end-start),peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,
                  peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,peak_nvml_mib=max(x.memory_mib for x in trace),
                  trace_columns=Sample._fields,trace=trace,token_ids=tokens,first_token=first,graph=capture,
                  text=tok.decode([first]+tokens),triple_repeat=repeated([first]+tokens))
    if capture:
        check(tokens==[int(v.argmax()) for v in expected],'graph tokens')
        del decoder
        verify=rt.ShortDecoder(model,capacity,True)
        verify.prefill(ids)
        for i,tokid in enumerate([first]+tokens[:-1]):
            check(torch.equal(verify.step(tokid).cpu(),expected[i]),f'graph logits {i}')
        report['graph_exact_logits_steps']=128
    return report

@contextlib.contextmanager
def board(name):
    records=[]
    with subprocess.Popen(['nvidia-smi','-i','0','--query-gpu=memory.used','--format=csv,noheader,nounits','-lms','50'],stdout=subprocess.PIPE,text=True) as proc:
        def sample():
            for line in proc.stdout:
                if line.strip().isdigit(): records.append((time.monotonic(),int(line)))
        thread=threading.Thread(target=sample)
        thread.start()
        try: yield records
        finally:
            proc.terminate()
            proc.wait()
            thread.join()
            save(name+'.smi.json',records)

def arm(name,s,mode,tok,p):
    check(name in ('bf16','ih4'),'arm')
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats()
    t0=time.monotonic()
    model=reference() if name=='bf16' else rt.load_packed(DEST,'cuda')
    if name=='ih4':
        check(model.lm_head.data is model.model.embed_tokens.data,'W8 tie')
        check(model.model.embed_tokens_per_layer.data.is_pinned(),'pinned')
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
    report=decode(model,p,s,tok,name=='ih4')
    out=dict(corpus=score,examples=examples,nan_logits=0,inf_logits=0,decode=report,
             total_peak_allocated_mib=max(pre_peak,report['setup_peak_mib'],report['peak_allocated_mib'],torch.cuda.max_memory_allocated()/2**20))
    print(name,report['tok_s'],report['peak_nvml_mib'],report['triple_repeat'])
    return out,logits

def measure(name,s,mode,tok,p):
    key=name+'-'+mode
    with board(key) as records:
        out,logits=arm(name,s,mode,tok,p)
    samples=[v for t,v in records]
    d=out['decode']
    window=[v for t,v in records if d['start']<=t<=d['end']]
    d.update(peak_nvidia_smi_mib=max(window),nvidia_smi_samples=len(window))
    out.update(peak_nvidia_smi_mib=max(samples),nvidia_smi_samples=len(samples))
    save(key+'.json',out)
    gc.collect()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    check(torch.cuda.memory_allocated()==0,name+' teardown')
    return logits

def run(s,mode):
    check(sha(DEST/'model.safetensors')==read(DEST/'quant_manifest.json')['model_sha256'],'pre-eval checkpoint')
    check(sha(DEST/'gemma4_spheremap.py')==read('parity-base.json')['runtime_sha256'],'runtime')
    tok=transformers.AutoTokenizer.from_pretrained(DEST,local_files_only=True)
    p=protocol(tok)
    check(p==read('protocol.json'),'protocol')
    q=measure('ih4',s,mode,tok,p)
    if mode=='base':
        ref=measure('bf16',s,mode,tok,p)
        summary=compare(ref,q)
        print(summary)
        save('comparison.json',summary)
