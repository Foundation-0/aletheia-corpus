import re,sys,collections
for f in sys.argv[1:]:
    c=collections.Counter(); r=collections.Counter()
    for l in open(f):
        p=l.rstrip('\n').split('\t')
        if len(p)<5: continue
        n=re.sub(r'Lean\.Name\.mk(Str|Num)|[()`]','',p[3]).strip()
        n=re.split(r'\.?«?_@»?',n)[0]
        n=n.replace('"','').replace(' ','.').strip('.'); s=re.sub(r'\d+','N',n.split('.')[-1])
        r[p[1]]+=1
        if p[1]=='-': c[(p[0],p[2],s if len(s)<30 else '…')]+=1
    print(f,dict(r))
    for k,v in c.most_common(75): print('  ',v,*k)
