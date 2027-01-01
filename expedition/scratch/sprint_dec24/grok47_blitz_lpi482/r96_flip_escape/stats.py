from analyze import *
for r in (95,96,97):
 A=[(h,F) for p in sorted(glob.glob('main?.bin')) for h,F in records(p) if h[1]==r]
 print(r,len(A),len(set(F for h,F in A)),[(min(t),max(t)) for t in zip(*(h for h,F in A))],collections.Counter(h[4] for h,F in A),sum(h[5]==0 for h,F in A))
 print('min',min(A,key=lambda x:x[0][2])[0])
 print('pre drop',collections.Counter(h[4] for p in sorted(glob.glob('main?.bin')) for h,F in records(p) if h[1]==r and h[0]<next((int(l.split()[1]) for l in open(p[:-3]+'log') if l.startswith('DROP')),1<<30)))
