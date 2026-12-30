from design48 import *
def prose_list():
    return [s for s in pools()['ood'] if re.fullmatch(r'[^.!?\n]{25,155}[.!?]',s)]
def stream(enc):
    # Identical prefix workload for growing prefill, with graph work interspersed.
    g=random.Random(47200)
    p=prose_list()
    v=vocabs()[SEEDS[0],'ood']
    frames=forms('ood')
    texts=[]
    for i in range(4096):
        if i%8==0:
            k,c,f=g.choice(frames)
            x,y=g.sample(v,2)
            s=f.format(x=x,y=y,r=g.choice(REL))
        elif i%64==1:s=g.choice(QTEST).format(x=g.choice(v),r='friend of the mentor')
        else:s=g.choice(p)
        texts.append(s)
    encs=enc.encode(texts)
    check(max(len(e.ids) for e in encs)<=256,'width')
    return texts,encs
