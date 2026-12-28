from pathlib import Path
rows=Path("deliverable/colouring.txt").read_text().splitlines()
n=len(rows)
boards=[]
for k,name in enumerate(['red','green','blue','black']):
 b=sum(1<<(i*n+j) for i,row in enumerate(rows) for j,v in enumerate(row) if v==str(k))
 boards.append(f'  | .{name} => 0x{b:x}')
out=Path('proof.in').read_text().replace('BOARDS','\n'.join(boards)).replace('ORDER',str(n)).replace('TARGET',str(n+1))
Path('build/Quadrilateral.lean').write_text(out)
