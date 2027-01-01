"""Read the exact ternary sweep and compare one-entry neighbors. Check binary mutations."""
from time import process_time
from density_audit import certificate,graph
start=process_time()
rows={}
for line in open('A_scan.log'):
    fields=line.split()
    if fields[:2]==['SCAN','012']:
        rows[fields[2]]=[list(map(int,x.split('/'))) for x in fields[7:12]]
pairs=freeze=0
ranked=[]
for f,a in rows.items():
    for i in range(9):
        for digit in '012':
            g=f[:i]+digit+f[i+1:]
            if g==f or g not in rows:continue
            pairs+=1
            b=rows[g]
            if all(y[0]==1 and y[2]>1 and x[0]>1 for x,y in zip(a,b)):
                freeze+=1
                ranked.append((min(x[0] for x in a),f,g))
print('homogeneous represented pairs directed',pairs,'frozen controls',freeze)
for score,f,g in sorted(ranked,reverse=True)[:5]:
    print('control',score,f,g,'maxima',[x[0] for x in rows[f]],'fixed counts',[x[2] for x in rows[g]])
print('above L squared to multiple fixed points at all L=8..12',
      sum(all(x[0]>L*L for L,x in enumerate(rows[f],8)) for _,f,g in ranked))
H=[int(i in (0,6,9)) for i in range(16)]
for r in (0xf4f690f4,0xf4f6d0f4):
    for i in range(32):
        s=r^(1<<i)
        if certificate(s,H) is None:
            print(f'{r:08x}',i,'OFF')
        else:
            print(f'{r:08x}',i,'ON',*(graph(s,L,H) for L in range(6,13)))
print('CPU_seconds %.6f'%(process_time()-start))
