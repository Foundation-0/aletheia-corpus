"""Resolve the PPL and KL disagreement into paired 512-token contexts."""
import gc
import json
from pathlib import Path
import sys
import torch

sys.path.insert(0,str(Path(__file__).resolve().parent))
from transfer import Net, dec, root


@torch.no_grad()
def main():
    torch.cuda.set_per_process_memory_fraction(.48)
    torch.set_float32_matmul_precision('highest')
    ids = dec.corpus(root)
    for arm in ('fp16','tail','adaptive','norm','nf4'):
        net = Net(arm)
        h = dec.contexts(net,ids)
        if arm=='fp16':
            teacher = h
        for start in range(0,4096,512):
            loss = kl = 0.
            for i in range(start,start+512,64):
                y = ids[i+1:i+65,None]
                a = net.head(teacher[i:i+64]).double().log_softmax(-1)
                b = net.head(h[i:i+64]).double().log_softmax(-1)
                loss -= b.gather(1,y).sum().item()
                kl += (a.exp()*(a-b)).sum().item()
                del a,b
            print(json.dumps(dict(arm=arm,window=start//512,nll=loss/512,kl=kl/512)),flush=True)
        del h,net
        gc.collect()
        torch.cuda.empty_cache()


if __name__=='__main__':
    main()
