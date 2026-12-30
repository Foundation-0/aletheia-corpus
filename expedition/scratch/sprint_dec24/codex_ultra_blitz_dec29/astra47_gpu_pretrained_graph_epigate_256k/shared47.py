from engine47 import *
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder('smol',label)
    for seed in SEEDS:
        pick,z,ptr=chosen('smol',seed)
        ss=obj(f'raw/old{seed}.json')
        scores=[]
        for start in range(0,len(ss),512):
            group=ss[start:start+512]
            encs=enc.encode(group)
            for i in range(0,len(group),128):
                es=encs[i:i+128];lens=[len(e.ids) for e in es]
                w=max(lens);check(w<=256 and min(lens)>0,'clause bound')
                ids=cuda([e.ids+[0]*(w-len(e.ids)) for e in es])
                last=cuda(lens)-1
                for j,h in enc.layers(ids,pick['layer']):pass
                if pick['variant']<2:x=h[torch.arange(len(es),device='cuda'),last].float()
                else:x=(h*(torch.arange(w,device='cuda')[None,:]<=last[:,None])[:,:,None]).sum(1,dtype=torch.float32)/(last[:,None]+1)
                scores.append(pred(z,x).cpu().numpy())
        np.concatenate(scores).astype('<f4').tofile(f'raw/old{seed}.logits')
        print(seed,len(ss))
    enc.finish()
