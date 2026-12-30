"""Verify historical prompts, refits and cross-batch stability."""
from evidence import check,sha,DEPLOY

# SHA-256 over each ordered ASTRA-32 column with one LF per value.
EXPECTED=dict(prompt_sha='5e920fc5423c3177c3309ac6422cf5dd4c4ed904de4cf01dcf04eb85e42c05dc',
              greedy_nl4='a41b1823e411fd309cc4c9f64ee987d24a5bb7ba5a7d85207989d42e5c280fdd',
              span_nl4='c607b074638e8469c25f1a4c1363e29ca2ce81b47b4821db4a27de6d4a555dc6',
              greedy_window='022d6f20e3c2cbc1a76e3e58e1a25d8a223cf6448fc5ab4b6bd274566885624e',
              span_window='7ed51cb0b7a605fc3def88c506f3c9ce51cd194f0d71630822f5a23bd9c26cc2')

def history(tables):
    rows=[r for r in tables['PREDICTIONS'] if r['T']!=2048]
    check(len(rows)==7680,'reference size')
    for k,expected in EXPECTED.items():
        actual=sha(''.join(r[k]+'\n' for r in rows).encode())
        tables['REPLICATION'].append(dict(field=k,current=actual,archived=expected,identical=int(actual==expected)))
    check(tables['REPLICATION'][0]['identical']==1,'archive prompt order')

def size_effect(d,tables):
    tests=sorted((c['batch'],bytes.fromhex(c['stream'])) for c in d['cells'] if c['arm']==DEPLOY and not c.get('oom'))
    for (b,x),(c,y) in zip(tests,tests[1:]):
        flags=[[x[96*i+j:96*i+j+32]!=y[96*i+j:96*i+j+32] for j in (0,32,64)] for i in range(b)]
        tables['BATCH_STABILITY'].append(dict(seed=d['seed'],smaller=b,larger=c,shared=b,
            divergent_rows=sum(map(any,flags)),**{k:sum(v[j] for v in flags) for j,k in enumerate(('greedy','copy','action'))}))
