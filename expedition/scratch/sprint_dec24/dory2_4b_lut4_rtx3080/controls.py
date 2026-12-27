"""Matched diagnostic controls. Import the packed IH-4 GEMV from the adjacent release."""
from common import *
from dory_lut4 import PackedLinear, PackedEmbedding
sys.path.append(str(Path(__file__).resolve().parent.parent/'gemma4_e4b_v2_release'))
import gemma4_spheremap as gemma

def ih4_fused(old):
    check(gemma.SEED==v2.SEED and gemma.M0==v2.M0 and gemma.M1==v2.M1,'IH-4 constant mismatch')
    spec=gemma.PackedSpec('projection',(old.out_features,old.in_features),2,True,())
    return gemma.PackedLinear(spec,old.data,old.scales,old.aux,old.dtype,old.bias)
class DecodeControl(nn.Module):
    def __init__(self,old):
        super().__init__()
        self.prefill=old
        self.one=ih4_fused(old)
    def forward(self,x):
        return self.one(x) if x.numel()==self.one.in_features else self.prefill(x)
def fused_baseline():
    model=v2.load_packed(base,'cuda')[0]
    for name,module in list(model.named_modules()):
        if isinstance(module,v2.PackedLinear) and module.kind==2:
            parent,child=name.rsplit('.',1)
            setattr(model.get_submodule(parent),child,DecodeControl(module))
    return model.eval()
def s63(arm):
    from dory_lut4 import architecture,diagonal
    folder=tmp/arm
    cfg=read(folder/'config.json')
    recipe=cfg.pop('lut4_config')
    model=architecture(folder,cfg)
    with safe_open(folder/'model.safetensors',framework='pt') as ckpt:
        get=lambda k:ckpt.get_tensor(k).cuda()
        lut=get('lut4.levels')
        check(tuple(lut.tolist())==v2.S63,'metal levels')
        for name,p in list(model.named_parameters()):
            path,leaf=name.rsplit('.',1)
            mod=model.get_submodule(path)
            if name in ckpt.keys():
                mod.register_parameter(leaf,nn.Parameter(get(name),requires_grad=False))
                continue
            w8=path in ('lm_head','model.embed_tokens')
            q=get(path+('.qweight_i8' if w8 else '.qindices_u4'))
            d=None
            if not w8 and arm=='metal': d=diagonal(p.shape[1],recipe['diagonal_seeds'][path],'cuda')
            if not w8 and arm=='raw' and not path.endswith('down_proj'):
                d=torch.ones(p.shape[1],device='cuda',dtype=torch.int8)
            cls=PackedEmbedding if isinstance(mod,nn.Embedding) else PackedLinear
            layer=cls(q,get(path+'.scales_f16'),d,lut,torch.bfloat16,getattr(mod,'bias',None))
            parent,_,child=path.rpartition('.')
            setattr(model.get_submodule(parent),child,layer)
    return model.eval()

def recurrent_variant():
    from dory_lut4 import load_packed
    from quantize import protect, levels
    model=load_packed(tmp/'lut','cuda')
    validation=read('protection.json')['isolated']
    ranked=sorted(validation,key=lambda key:-validation[key]['kl'])
    shared=[k for k in ranked if 14<=validation[k]['layer']<=37]
    unshared=[k for k in ranked if k not in shared]
    pins=shared[:3]+unshared[:3]
    source=Source()
    lut=levels('lut')
    for path in pins:
        w=source[path+'.weight'].cuda().float()
        q,sc=protect(w)
        parent,child=path.rsplit('.',1)
        setattr(model.get_submodule(parent),child,PackedLinear(q,sc,None,lut,torch.bfloat16))
        del w
    save('loop-pins.json',pins)
    return model.eval()
