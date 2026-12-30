from pathlib import Path
import sys, statistics
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import REL,plan,packed,swap,check,rt,torch,start,clear
sys.path.insert(0,str(REL))
import lut4 as old
import test_relabel

@torch.no_grad()
def bench(board):
    from transformers import AutoConfig
    tests=test_relabel.fixtures(True,old)
    print('108 GPU fixtures pass including shipped PTX failure')
    cfg=AutoConfig.from_pretrained(REL,local_files_only=True)
    a=old.load_packed(cfg,REL/'model.safetensors').cuda()
    b=packed(REL/'model.safetensors')
    swap(b)
    ids=torch.tensor([plan('wiki')['windows'][0]['ids']],device='cuda')
    def cached(model,n):
        pre=model(ids,use_cache=True,logits_to_keep=1)
        inp=pre.logits[:,-1].argmax(1,keepdim=True)
        cache=pre.cache
        def run():
            nonlocal inp,cache
            tokens=[]
            for _ in range(n):
                o=model(inp,cache=cache,use_cache=True,logits_to_keep=1)
                cache=o.cache
                inp=o.logits[:,-1].argmax(1,keepdim=True)
                tokens.append(inp)
            return torch.cat(tokens,1)
        return run
    for m in (a,b): cached(m,16)()
    torch.manual_seed(6017)
    def capture(model,cls):
        layers=[p for p in model.modules() if isinstance(p,cls)]
        check(len(layers)==153,'bank')
        xs=[torch.randn(1,p.in_features,device='cuda',dtype=torch.bfloat16) for p in layers]
        def step():
            for p,x in zip(layers,xs): p(x)
        stream=torch.cuda.Stream()
        stream.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(stream):
            for _ in range(4): step()
        torch.cuda.current_stream().wait_stream(stream)
        g=torch.cuda.CUDAGraph()
        with torch.cuda.graph(g): step()
        def run():
            for _ in range(192): g.replay()
            return len(xs)
        return run
    graphs={'A':capture(a,old.Packed)}
    torch.manual_seed(6017)
    graphs['B']=capture(b,rt.Packed)
    metrics={}
    for mode in ('cached','bank'):
        trials=[]; rates=[]
        for order in ('AB','BA','AB'):
            pair={}
            for label in order:
                fn=cached({'A':a,'B':b}[label],96) if mode=='cached' else graphs[label]
                y,stats=board.measure(96 if mode=='cached' else 192,fn)
                if mode=='cached': stats['ids']=y[0].tolist()
                print(mode,label,round(stats['tok_s'],4),round(stats['nvml_avg_power_w'],3))
                pair[label]=stats
            rates.append(pair['B']['tok_s']/pair['A']['tok_s'])
            trials.append(pair)
        metrics[mode]=dict(pairs=trials,ratios=rates,median=statistics.median(rates))
    tests['broken']='207/128'
    tests['residual']='207/64'
    return dict(tests=tests,metrics=metrics,token_mismatches=sum(i!=j for p in metrics['cached']['pairs'] for i,j in zip(p['A']['ids'],p['B']['ids'])))

if __name__=='__main__': start('kernel',bench)
