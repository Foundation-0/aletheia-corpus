from common import *
sys.path.insert(0,str(DEST))
import gemma4_spheremap as rt
from torch.nn.functional import cosine_similarity
def score(w,layer):
    signal=error=lookup_error=0.
    worst=0.
    for i in range(0,len(w),1024):
        x=w[i:i+1024].cuda().double()
        if layer.kind==8:
            y=layer.data[i:i+1024].cuda().float()*layer.scales[i:i+1024,None].cuda().float()
            ids=torch.arange(i,i+len(x),device='cuda')[None]
            lookup=layer(ids)[0]
            scale=layer.embed_scale
            check(torch.equal(lookup,y.bfloat16()*scale),'lookup parity')
            z=lookup.double()/scale.double()
            worst=max(worst,(z-x).abs().max().item())
            lookup_error+=(z-x).square_().sum().item()
        else:
            y=layer.decode_rows(i,i+len(x),torch.float32)
        signal+=x.square().sum().item()
        error+=(x-y).square().sum().item()
    if signal==0:
        check(error==0,'nonzero reconstruction')
        return None,None
    lookup=dict(rows=len(w),bf16_cast_sqnr_db=10*math.log10(signal/lookup_error),
                max_abs_unscaled=worst,exact_vs_w8_reference=True,table_device=str(layer.data.device),
                pinned=layer.data.is_pinned(),bytes=layer.data.nbytes+layer.scales.nbytes) if layer.kind==8 else None
    return 10*math.log10(signal/error),lookup

def run(s,mode):
    import transformers
    from protocol import protocol
    tok=transformers.AutoTokenizer.from_pretrained(DEST,local_files_only=True)
    p=protocol(tok)
    check(p==protocol(transformers.AutoTokenizer.from_pretrained(BASE,local_files_only=True)),'tokenizer')
    save('protocol.json',p)
    check(transformers.AutoConfig.from_pretrained(DEST,local_files_only=True).model_type=='gemma4_text','config')
    manifest=read(DEST/'quant_manifest.json')
    model=rt.architecture(DEST)
    specs=list(rt.layout(model))
    db,lookups,zero={}, {}, []
    original=0
    with safe_open(DEST/'model.safetensors',framework='pt') as ck:
        rt.inventory(specs,ck)
        for sp in specs:
            key=(sp.name if sp.kind==16 else sp.name+'.weight').replace('model.','model.language_model.',1)
            w=load(key)
            if sp.kind==16:
                check(torch.equal(w,ck.get_tensor(sp.name)),key)
                original+=1
                continue
            layer=rt.packed_module(ck,sp,'cuda')
            check(torch.isfinite(layer.scales).all().item() and layer.scales.min().item()>=0,sp.name)
            val,lookup=score(w,layer)
            if val is None: zero.append(key)
            else: db[key]=val
            if lookup:
                lookups[key]=lookup
                print(key,lookup)
            del layer
    check(set(db)==set(manifest['sqnr_db']),'matrix keys')
    worst=max(abs(db[k]-manifest['sqnr_db'][k]) for k in db)
    print('worst dB difference',worst,original,len(db),len(zero))
    save('roundtrip.json',dict(original=original,decoded=len(db)+len(zero),zero=zero,lookup=lookups,max_abs_sqnr_delta_db=worst,measured_db=db))
    check(worst<1e-4,'independent SQNR')
