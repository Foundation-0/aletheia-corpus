"""Post-lock 512 Ki diagnostics. Cover remaining seeds and hop counts with first trials."""
from live48 import byte_run
from core48 import *
from fixtures48 import *
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder(obj('LOCK.json')['winner'],label)
    for i,seed in enumerate(SEEDS[1:],1):
        params=chosen(enc.kind,seed)
        lengths=obj(root(enc.kind,seed)+'.lengths.json')
        t=524288
        parts=list(episodes(trial(seed,t,i),lengths,partitions(lengths)))
        common=parts[0][1]
        j=tokens=0
        while tokens<t-224:
            tokens+=lengths[common[j]];j+=1
        check(tokens==t-224,'fork')
        state=empty(1)
        prefix=byte_run(enc,params,state,common[:j])
        rows=[]
        for b,seq,n in parts:
            check(seq[:j]==common[:j],'fork identity')
            end=state.clone()
            tail=byte_run(enc,params,end,seq[j:])
            rows.append([t,b,encoded_identity(seq,lengths)[1],prefix+tail,end.cpu().numpy().tobytes().hex()])
        store('raw/live'+str(seed)+'.gz',rows)
        print('extra direct replay',seed,i,j)
        del state,end,params
    enc.finish()
    del enc.net,enc
