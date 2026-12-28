"""Layer-outer BF16 passes with bounded activations, and singleton reference hooks."""
from common import *

def restore(layer,i):
    state={k:source(f'model.layers.{i}.'+k).cuda() for k in layer.state_dict()}
    layer.load_state_dict(state,assign=True,strict=True)

def base():
    m=rt.architecture(SRC,'cuda')
    m.model.embed_tokens=rt.HostEmbedding(source('model.embed_tokens.weight'),'cuda')
    m.model.norm.weight=torch.nn.Parameter(source('model.norm.weight').cuda(),requires_grad=False)
    m.lm_head.weight=torch.nn.Parameter(source('lm_head.weight').cuda(),requires_grad=False)
    return m.eval()

def stream(m,resident=0):
    hooks=[]
    for i,layer in enumerate(m.model.layers):
        if i<resident:
            restore(layer,i)
            continue
        empty=layer.state_dict()
        def before(layer,args,i=i):
            restore(layer,i)
        def after(layer,args,out,empty=empty):
            layer.load_state_dict(empty,strict=True,assign=True)
            torch.cuda.empty_cache()
        hooks.append(layer.register_forward_pre_hook(before))
        hooks.append(layer.register_forward_hook(after,always_call=True))
    return hooks

def blocks(m,x,batch,mode):
    """Keep at most 160 windows in host memory. No layer holds an entire BF16 shard."""
    pos=torch.arange(x.size(1),device='cuda')[None]
    check(m.model.config.is_causal==(mode=='causal'),'mask')
    for base in range(0,len(x),160):
        host=[m.model.embed_tokens(t).cpu() for t in x[base:base+160].split(batch)]
        rope=m.model.rotary_emb(host[0].cuda(),pos)
        for i,layer in enumerate(m.model.layers):
            empty=layer.state_dict()
            restore(layer,i)
            for j,t in enumerate(host):
                host[j]=layer(t.cuda(),attention_mask=None,position_ids=pos,position_embeddings=rope,
                              use_cache=False).cpu()
            layer.load_state_dict(empty,strict=True,assign=True)
            torch.cuda.empty_cache()
            if i%8==1: print('BF16',mode,'start',base,'layer',i)
        for h in host:
            yield m.model.norm(h.cuda())
        del host
