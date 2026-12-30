import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from streams47 import *
from tokenizers import Tokenizer
if __name__=='__main__':
    tok=Tokenizer.from_file(str(snapshot('smol')/'tokenizer.json'))
    for seed in SEEDS:
        ss=corpus(seed)
        lengths={s:len(e.ids) for s,e in zip(ss,tok.encode_batch(ss,add_special_tokens=False))}
        print(seed,len(ss),max(lengths.values()),flush=True)
        by=partitions(lengths)
        check(all([s for j,s in boundaries(t.encode())]==[t] for t in ss),'bad clause')
        for tr in cases(seed):
            for b,seq,n in episodes(tr,lengths,by):
                check(sum(map(lengths.__getitem__,seq))==tr['t'],'tokens')
        dump(f'raw/streams{seed}.json',lengths)
