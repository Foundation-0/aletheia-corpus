from probe import *
def hooks(own,opp,n,d=5):
    l=logicals(own,opp,n,d)
    options=[]
    for row in own:
        pairs=[s for i,j in combinations(row,2) if not any((s:=(1<<i)|(1<<j)) & w==s for w in l)]
        poss=[(a,b) for a,b in combinations(pairs,2) if not a&b] if len(row)==5 else [(a,sum(1<<i for i in row)^a) for a in pairs if (sum(1<<i for i in row)^a) in pairs]
        options.append(poss)
    return options
if __name__=='__main__':
 for f in sorted(Path('.').glob('promote-76-1[345]-5*')):
    d=json.loads(f.read_text());x,z=d['X'],d['Z']
    print(f,Counter(map(len,hooks(x,z,76))),Counter(map(len,hooks(z,x,76))),flush=True)
