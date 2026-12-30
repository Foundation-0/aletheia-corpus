"""Split firewall. Only boolean exclusions cross into ID material generation."""
from design48 import *
from collections import Counter

@functools.lru_cache(None)
def stems(w):
    out={w}
    for suffix in ('ies','ied','ier','iest','ed','ing','er','est','es','s','ly','ness','ation','ment','able','al','ful','less','ity','ion','ically','ally','y'):
        if w.endswith(suffix) and len(w)-len(suffix)>=3:
            v=w[:-len(suffix)]
            out.update((v,v+'e'))
            if v[-1]==v[-2]:out.add(v[:-1])
            if suffix.startswith('i'):out.add(v+'y')
    return out
@functools.lru_cache(None)
def held():
    sig=signatures(forms('ood'))
    check(len(sig['cues'])==37,'cue inventory')
    return sig,set.union(*(stems(c) for c in sig['cues']))
SNOW=set(obj("SNOWBALL.json")) if Path("SNOWBALL.json").exists() else set()
@functools.lru_cache(None)
def safe_word(w):
    return stems(w).isdisjoint(held()[1]) and sha(w.encode()) not in SNOW
def permitted(s):
    return all(safe_word(w) for w in words(s))
@functools.lru_cache(None)
def backgrounds(part):
    return [s for s in filler(part) if permitted(s)]
def extras(seed,part,nq,np):
    rng=random.Random(seed+(47 if part=='train' else 48))
    q=[s for s in (Q if part=='train' else QV) if permitted(s)]
    v=vocabs()[seed,part]
    for i in range(nq):
        x=rng.choice(v);rels=rng.choices(range(3),k=i%4+1)
        yield ('query',x,rels[::-1],'',rng.choice(q).format(x=x,r=' of the '.join(REL[j] for j in rels)))
    for s in rng.sample(backgrounds(part),np):yield ('prose','',[],'',s)
def original(seed,part):
    return [(k,x,[r],y,s) for k,c,j,p,x,r,y,s in samples(seed,part) if permitted(s)]
def audit(rows):
    vocab={w for *_,s in rows for w in words(s)}
    sig,roots=held()
    counts=[len(vocab&sig['cues']),len(set.union(*(stems(w) for w in vocab))&roots)]
    check(sum(counts)==0 and all(safe_word(w) for w in vocab),'quarantine')
    return dict(counts=dict(Counter(r[0] for r in rows)),vocabulary=len(vocab),cue_hits=counts[0],stem_hits=counts[1],
                sha256=sha(json.dumps(rows,sort_keys=True).encode()))
