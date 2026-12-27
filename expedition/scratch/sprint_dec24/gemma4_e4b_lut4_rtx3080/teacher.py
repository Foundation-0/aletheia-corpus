from common import *
from protocol import protocol
class HostPLE(torch.nn.Module):
    def __init__(self,emb):
        super().__init__()
        self.weight=emb.weight
        self.register_buffer('scale',emb.embed_scale,persistent=False)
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

def dialogue(model,p):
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

def validate(m,tok):
    ids,info=corpus('validation',tok)
    x,_=batch(ids[:512])
    directory=TMP/'cal'
    directory.mkdir(exist_ok=True)
    paths=[]
    handles=[]
    def hook(mod,args,path):
        save_tensor(args[0].reshape(512,-1),directory/path)
        paths.append(path)
    for name,layer in m.model.named_modules():
        if isinstance(layer,torch.nn.Linear):
            handles.append(layer.register_forward_pre_hook(lambda l,a,path='model.'+name:hook(l,a,path)))
    m.model(input_ids=x,use_cache=False)
    for h in handles: h.remove()
    check(len(set(paths))==len(paths)==343,'projection coverage')
    save('validation.json',dict(corpus=info,observations=512,active=sorted(paths)))
    print('validation',len(paths))

def verify_kv(m):
    stores,uses={},{}
    missing=[]
    for i,layer in enumerate(m.model.layers):
        a=layer.self_attn
        if a.store_full_length_kv: stores[a.layer_type]=i
        if a.is_kv_shared_layer:
            uses[str(i)]=stores[a.layer_type]
            for key in ('k_proj','v_proj','k_norm'):
                name=f'model.language_model.layers.{i}.self_attn.{key}.weight'
                check(not hasattr(a,key) and name in INDEX,name)
                missing.append(name)
    check(set(stores.values())=={22,23} and list(uses)==list(map(str,range(24,42))),'KV')
    source={k for k in INDEX if k.startswith('model.language_model.')}
    active={k.replace('model.','model.language_model.',1) for k in m.state_dict() if k!='lm_head.weight'}
    print('extra',source-active-set(missing),active-source)
    check(source-active==set(missing) and active<=source,'extra keys')
    save('sharing.json',dict(stores=stores,reuse=uses,absent=missing))
    print(stores,uses)
def run(s,mode):
    tok=tokenizer()
    check(protocol(tok)==P,'v2 protocol')
    m=reference()
    verify_kv(m)
    validate(m,tok)
    d,z=dialogue(m,P)
    print(d)
    check(d['logits_sha256']==PRIOR['bf16']['corpus']['logits_sha256'],'BF16 dialogue')
    save_tensor(z,TMP/'dialogue')
    del z
    ids,meta=corpus('test',tok)
    print(meta)
    t=time.monotonic()
    windows=[]
    # Preserve the original singleton batch for the first 512 targets.
    for start in [0]+list(range(512,len(ids),2048)):
        x,y=batch(ids[start:start+(512 if start==0 else 2048)])
        h=m.model(input_ids=x,use_cache=False).last_hidden_state.reshape(-1,2560)[:len(y)]
        save_tensor(h,TMP/f'h{start}')
        stats=torch.cat([scored(capped(m.lm_head,c),yy) for c,yy in zip(h.split(128),y.split(128))])
        check(torch.isfinite(stats).all().item(),'finite')
        windows.extend(c.sum(0).tolist() for c in stats.split(512))
        if start==0:
            print(numbers(windows[0]))
            check(abs(numbers(windows[0])['ppl']-43.46453913200811)<1.e-4,'BF16 WikiText prefix')
        if len(windows)%32==1 or len(windows)==meta['windows']:
            summary=numbers(np.sum(windows,axis=0))
            print(round(time.monotonic()-t,2),summary,torch.cuda.max_memory_allocated()/2**20)
            save('quality-bf16.json',dict(dataset=meta,dialogue=d,windows=windows,summary=summary))
    check(summary['tokens']==len(ids),'coverage')
