from common import *
from teacher import dialogue,compare

def initial(model,arm):
    d,z=dialogue(model,P)
    base=get_tensor(TMP/'dialogue').view_as(z).cpu()
    comp=compare(base,z)
    d.update(kl=comp['kl_bf16_to_ih4_nats'],top1_matches=comp['matches'],top1_pct=100*comp['top1'])
    if arm=='ih4':
        check(d['logits_sha256']==PRIOR['ih4']['corpus']['logits_sha256'],'IH4 logits')
    print('dialogue',d)
    return d

def run(s,arm):
    tok=tokenizer()
    ids,meta=corpus('test',tok)
    bf=read('quality-bf16.json')
    check(bf['dataset']==meta,'corpus')
    sha256=PRIOR['file_sha256']['model.safetensors'] if arm=='ih4' else read('build-'+arm+'.json')['sha256']
    loader=sha(DEST/'gemma4_spheremap.py' if arm=='ih4' else 'gemma4_lut4.py')
    model=load_model(arm)
    if arm=="ih4" and "batched" in sys.argv:
        import replay
        replay.install(model)
    t=time.monotonic()
    print('loaded',arm,torch.cuda.memory_allocated()/2**20)
    windows=[]
    last=Path(f'quality-{arm}.json')
    if 'resume' in sys.argv and last.exists():
        partial=read(last)
        check(partial['sha256']==sha256 and partial['loader_sha256']==loader and partial['dataset']==meta,'resume')
        windows=partial['windows']
        d=partial['dialogue']
        check(len(windows)%4==1,'incomplete batches')
    else:
        d=initial(model,arm) if arm!='raw' else None
    if arm=='raw': ids=ids[:16384]
    teacher=load('model.language_model.embed_tokens.weight').cuda()
    for start in [0]+list(range(512,len(ids),2048)):
        if start<512*len(windows): continue
        x,y=batch(ids[start:start+(512 if start==0 else 2048)])
        h=model.model(input_ids=x,use_cache=False).last_hidden_state.reshape(-1,2560)[:len(y)]
        ref=get_tensor(TMP/f'h{start}').reshape(-1,2560)[:len(y)]
        scores=[]
        for a,b,c in zip(h.split(128),ref.split(128),y.split(128),strict=True):
            z=capped(model.lm_head,a)
            z0=torch.tanh(F.linear(b,teacher)/30.)*30.
            scores.append(scored(z,c,z0))
            del z,z0
        stats=torch.cat(scores)
        check(torch.isfinite(stats).all().item(),'nonfinite scores')
        windows.extend(c.sum(0).tolist() for c in stats.split(512))
        if start==0:
            w=numbers(windows[0])
            print('prefix',time.monotonic()-t,w)
            if arm=='ih4':
                check(abs(w['ppl']-56.12861928388633)<1e-4 and abs(w['kl']-0.30891801374437355)<1e-5 and w['top1_matches']==414,'IH4 first window')
        if len(windows)%16==1 or len(windows)==math.ceil(len(ids)/512) or arm=='ih4':
            summary=numbers(np.sum(windows,axis=0))
            print(arm,round(time.monotonic()-t,2),summary,torch.cuda.max_memory_allocated()/2**20)
            save(last,dict(dataset=meta,sha256=sha256,loader_sha256=loader,dialogue=d,windows=windows,summary=summary))
        if 'prefix' in sys.argv and start==0: return
    check(summary['tokens']==len(ids),'coverage')
