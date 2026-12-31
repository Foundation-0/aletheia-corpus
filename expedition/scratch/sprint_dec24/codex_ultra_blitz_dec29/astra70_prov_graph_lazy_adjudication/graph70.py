"""Append-only evidence, local retrieval, and one common zero-shot prompt. No labels."""
from fixtures70 import REL, ids, need, pin, FLAT, SLIDE, NULL, PREV
import collections, functools, hashlib, heapq, math, re, string, sys, time

Edge=collections.namedtuple('Edge','x r y t text prev')
class Graph:
    __slots__=('xr','x','y')
    def __init__(self):
        self.xr,self.x,self.y={},{},{}
    def add(self,e):
        for index,k in ((self.xr,(e.x,e.r)),(self.x,e.x),(self.y,e.y)):
            index.setdefault(k,[]).append(e)
    def find(self,x,r):
        return self.xr.get((x,r),())
    def edges(self):
        return sorted((e for bucket in self.xr.values() for e in bucket),key=lambda e:e.t)
    def size(self):
        # Reachable CPython object bytes, including spare list/dict capacity. Count aliases once.
        seen=set()
        def visit(x):
            if id(x) in seen:
                return 0
            seen.add(id(x))
            z=sys.getsizeof(x)
            if isinstance(x,dict):
                z+=sum(visit(k)+visit(v) for k,v in x.items())
            if isinstance(x,(tuple,list)):
                z+=sum(map(visit,x))
            return z
        return visit(self)+sum(visit(x) for x in (self.xr,self.x,self.y))

class Stream:
    __slots__=('graph','t','last','previous')
    def __init__(self,previous):
        self.graph=Graph()
        self.t=0
        self.last=''
        self.previous=previous
    def push(self,s,length,op):
        self.t+=length
        if op[2]:
            need(op[0] and len(op[1])==1,'invalid proposal')
            self.graph.add(Edge(op[0],op[1][0],op[2],self.t,s,self.last))
        if self.previous:
            self.last=s

def ingest(seq,lens,ops,previous=True):
    st=Stream(previous)
    for s in seq:
        st.push(s,lens[s],ops[s])
    return st.graph

def scramble(g,prev):
    # Relabel both endpoints AND every occurrence in provenance. Leave query and targets fixed.
    names=sorted(set(g.x)|set(g.y),key=lambda w:hashlib.sha256(('70/'+w).encode()).digest())
    alias=dict(zip(names,names[1:]+names[:1],strict=True))
    def replace(s):
        return re.sub('[A-Za-z]+',lambda m:alias.get(m[0],m[0]),s)
    out=Graph()
    for x,r,y,t,s,p in g.edges():
        out.add(Edge(alias[x],r,alias[y],t,replace(s),replace(p) if prev else ''))
    return out

def bfs(g,x,rs):
    front={x}
    found={}
    for r in rs:
        es=[e for a in sorted(front) for e in g.find(a,r)]
        found.update((e.t,e) for e in es)
        front={e.y for e in es}
    need(len(found)<=24,'BFS overflow')
    return [found[t] for t in sorted(found)], front

@functools.lru_cache(None)
def terms(t):
    return collections.Counter(re.findall('[a-z0-9]+',t.lower()))

class BM25:
    """All closed context clauses, including repetitions. No adjacency or neighbor expansion."""
    def __init__(self,seq):
        self.N=len(seq)
        self.post=collections.defaultdict(list)
        self.dl=[]
        for i,s in enumerate(seq):
            bag=terms(s)
            self.dl.append(bag.total())
            for w,v in bag.items():
                self.post[w].append((i,v))
        self.mean=sum(self.dl)/self.N
    def search(self,x,rs):
        scores=collections.defaultdict(float)
        for term in [x.lower()]+[REL[r] for r in rs]:
            p=self.post.get(term,())
            idf=math.log1p((self.N-len(p)+.5)/(len(p)+.5))
            for i,v in p:
                scores[i]+=idf*2.2*v/(v+1.2*(.25+.75*self.dl[i]/self.mean))
        top=heapq.nsmallest(16,scores,key=lambda i:(-scores[i],i))
        if len(top)<16:
            top+=list(i for i in range(min(32,self.N)) if i not in scores)[:16-len(top)]
        return sorted(top)

def flat_input(seq,lens,ops):
    # A flat document has a time and a surface string. Candidate extraction after retrieval only.
    offsets=[]
    n=0
    for t in seq:
        n+=lens[t]
        offsets.append(n)
    index=BM25(seq[:-1])
    def retrieve(x,rs,slide):
        if slide:
            toks=[]
            i=len(seq)
            while len(toks)<4096:
                i-=1
                toks[:0]=ids(seq[i])
            suffix=toks[-4096:]
            hits=range(i+int(len(toks)>4096),len(seq)-1)
        else:
            suffix=None
            hits=index.search(x,rs)
        choices={ops[seq[j]][2] for j in hits if ops[seq[j]][2] and ops[seq[j]][1]==[rs[-1]]}
        return [(offsets[j],seq[j],'') for j in hits],choices,suffix
    return retrieve

HEADER="""<|im_start|>system
Answer a multiple-choice question using only the record below. Track the current holder of each role in chronological order. Accept direct facts and official appointments. A later correction replaces the old holder. A revocation ends the role. Ignore denials, speculation, hypotheticals, quotations, diaries, letters, hearsay and unapproved drafts. A preceding sentence may mark an entry as fictional or official.<|im_end|>
<|im_start|>user
Record (oldest first):
"""
QUESTION="""
Start with {x}. Follow these roles in order: {path}.
Who is the final person? Choose NONE if any required role has no established current holder.
{options}
Reply with only the letter of the best answer.<|im_end|>
<|im_start|>assistant
"""
STEP='[Step {i}] {text}'
PRECEDING='Previous sentence: {prev}\nEntry: '
def prompt(x,rs,rows,choices,suffix):
    choices=sorted(choices)+['NONE']
    need(len(choices)<=26,'choice cap')
    labels=string.ascii_uppercase[:len(choices)]
    options='\n'.join(f'{k}. {w}' for k,w in zip(labels,choices,strict=True))
    question=QUESTION.format(x=x,path=' -> '.join(REL[r] for r in rs),options=options)
    if suffix is None:
        record='\n'.join(STEP.format(i=i,text=(PRECEDING.format(prev=p) if p else '')+s)
                         for i,(_,s,p) in enumerate(rows,1))
        body=list(ids(record))
    else:
        body=suffix
    tokens=list(ids(HEADER))+body+list(ids(question))
    return tokens,choices,len(body)

def adjudicate(score,arm,q,source,previous=False):
    start=time.monotonic_ns()
    x,rs=q
    trace=[]
    answer='NONE'
    if x and rs:
        hopwise=arm not in ('P2',FLAT,SLIDE)
        for route in ([[r] for r in rs] if hopwise else [rs]):
            t=time.monotonic_ns()
            suffix=None
            if arm in [FLAT,SLIDE]:
                rows,choices,suffix=source(x,route,arm==SLIDE)
            else:
                if hopwise:
                    es=list({e.t:e for e in source.find(x,route[0])}.values())
                    choices={e.y for e in es}
                else:
                    es,choices=bfs(source,x,route)
                rows=[(e.t,e.text,e.prev if previous else '') for e in es]
            retrieval=time.monotonic_ns()-t
            tokens,options,body=prompt(x,route,rows,choices,suffix)
            logits,norm,lp=score(tokens,len(options))
            best=max(range(len(options)),key=lp.__getitem__)
            answer=options[best]
            trace.append(dict(x=x,rs=route,offsets=[t for t,_,_ in rows] if suffix is None else [-4096],
                              options=options,input_sha=pin(tokens),tokens=len(tokens),body=body,
                              logits=logits,logZ=norm,logp=lp,choice=answer,lookup_ns=retrieval))
            if answer=='NONE':
                break
            x=answer
    return dict(answer=answer,trace=trace,ns=time.monotonic_ns()-start)
