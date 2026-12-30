"""Post-lock numerical isolation of the first direct vs memoized operand difference."""
from core48 import *
from fixtures48 import *
def mismatch(m):
    seed=24089
    lens=obj(root(m,seed)+'.lengths.json')
    tr=trial(seed,524288,2)
    _,seq,_=next(episodes(tr,lens,partitions(lens)))
    _,_,_,tape,_=next(load('raw/live24089.gz'))
    bank=textbank(m,seed)
    logged=dict(zip(bank,np.fromfile(root(m,seed)+'.events',dtype='<i8').reshape(-1,5).tolist(),strict=True))
    index=next(j for j,(s,(p,op)) in enumerate(zip(seq,tape)) if p[:3]!=logged[s][:3])
    item=seq[index];synthetic=bank[len(prose_list()):]
    def batch(arr,i):return arr[i//96*96:i//96*96+96],i%96
    grid=batch(synthetic,synthetic.index(item))
    direct=batch(seq,index)
    return item,index,grid,direct,logged[item],tape[index][0]
@torch.no_grad()
def run(stage,board,label):
    m=obj('LOCK.json')['winner']
    enc=Encoder(m,label)
    params=chosen(m,24089)
    item,index,grid,direct,a,b=mismatch(m)
    def score(name,group,row,width=None,count=None):
        data=prep(group,enc.encode(group),width,count)
        ids,idx,meta,extent=[cuda(z) for z in data]
        h=enc.embed(ids,idx)
        operands=decode_heads(params[1],h,meta,extent)
        joint,tags,intent=params[1](h,meta)
        w=len(spans(item))
        return dict(context=name,batch=len(group),row=row,width=ids.size(1),spans=meta.size(1),op=operands[row].tolist(),
            hidden=sha(h[row,:,:w+1].cpu().contiguous().view(torch.uint8).numpy().tobytes()),intent=intent[row].tolist(),
            tags=tags[row,:w].tolist(),best=joint[row].argmax().item(),top=joint[row].topk(2).values.tolist())
    rows=[score('grid',*grid),score('direct',*direct)]
    for width in sorted({r['width'] for r in rows}):
        for count in sorted({r['spans'] for r in rows}):
            for pos in [grid[1],direct[1]]:
                rows.append(score('repeated', [item]*96,pos,width,count))
    dump('raw/padding.json',dict(index=index,text=item,grid=a,direct=b,observations=rows))
    print('padding',[(v['width'],v['spans'],v['row'],bool(v['op'][0])) for v in rows])
    enc.finish()
    del enc.net,params,enc
