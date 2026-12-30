"""Shared FP32 training loop, timing and input provenance."""
import hashlib, torch
from torch import nn
from torch.nn import functional as F
from protocol import HOME,sha,need

def configure():
    torch.backends.cuda.enable_flash_sdp(False)
    torch.backends.cuda.enable_mem_efficient_sdp(False)
    torch.backends.cuda.enable_cudnn_sdp(False)

def inputs(plan):
    out={}
    for file,pin in plan['sources'].items():
        if file.endswith('.parquet'):
            path=HOME/file
            need(sha(path)==pin,file)
            tag=('wiki' if 'wikitext' in file else 'python')+'_'+path.name.split('-')[0]
            out[tag]=path
    return out

def tensor_sha(tensors):
    h=hashlib.sha256()
    for t in tensors:
        h.update(t.detach().cpu().contiguous().numpy().tobytes())
    return h.hexdigest()

def initialize(seed,model,arm):
    torch.manual_seed(seed)
    net=model(arm).cuda()
    return net,torch.optim.AdamW(net.parameters(),lr=.002,weight_decay=.01,fused=True)

def fit(board,key,seed,model,arm,objective,steps):
    def updates(net,opt,n):
        losses=[]
        for i in range(n):
            opt.zero_grad(set_to_none=True)
            parts=objective(net,i)
            sum(parts).backward()
            nn.utils.clip_grad_norm_(net.parameters(),1.,error_if_nonfinite=True)
            opt.step()
            losses.append([x.item() for x in parts])
        return losses
    updates(*initialize(seed,model,arm),4)
    net,opt=initialize(seed,model,arm)
    start=tensor_sha(net.parameters())
    losses=board.measure(key,steps*2048,lambda:updates(net,opt,steps))
    return net.eval(),dict(arm=arm,seed=seed,initial=start,final=tensor_sha(net.parameters()),
        params=sum(v.numel() for v in net.parameters()),losses=losses,key=key)

def scores(logits,labels):
    return F.cross_entropy(logits.flatten(0,1),labels.flatten(),reduction='none').reshape_as(labels).mean(1).tolist()
