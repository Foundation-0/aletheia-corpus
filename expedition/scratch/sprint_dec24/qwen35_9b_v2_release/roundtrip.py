from common import *
sys.path.insert(0,str(DEST))
import qwen35_spheremap as rt
def score(w,layer):
    signal=error=0.
    for i in range(0,len(w),1024):
        x=w[i:i+1024].cuda().double()
        y=layer.decode_rows(i,i+len(x),torch.float32)
        signal+=x.square().sum().item()
        error+=(x-y).square().sum().item()
    return 10*math.log10(signal/error)
def run(s,mode):
    manifest=read(DEST/'quant_manifest.json')
    model=rt.architecture(DEST)
    specs=list(rt.layout(model))
    db={}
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
            db[key]=score(w,layer)
            del layer
            if len(db)%25==0: print(len(db),db[key])
    check(set(db)==set(manifest['sqnr_db']),'matrix keys')
    worst=max(abs(db[k]-manifest['sqnr_db'][k]) for k in db)
    print('worst dB difference',worst)
    save('roundtrip.json',dict(original=original,decoded=len(db),max_abs_sqnr_delta_db=worst,measured_db=db))
    check(worst<1e-4,'independent SQNR')
