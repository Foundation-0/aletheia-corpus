from pathlib import Path
def block(n,k,m,a):
 ds=[y-x for r in a for j,x in enumerate(r) for y in r[j+1:]]
 tag=sum((i+1)<<(10*d)for i,d in enumerate(ds))
 name=f'n{n}k{k}'
 mark='List.Mem.head _'
 for j in range(a.index(next(r for r in a if r[-1]==m))*(k+1)+k):
  mark=f'List.Mem.tail _ ({mark})'
 rows=',\n   '.join(str(r) for r in a)
 return f'''
def rows_{name} : List (List Nat) :=
  [{rows}]

theorem {name} : DTS {n} {k} {m} :=
  certify {n} {k} {m} rows_{name}
    0x{tag:x}
    rfl rfl rfl
    ({mark})

#print axioms {name}
'''
def write(files):
 s=Path('template').read_text()
 for f in files:
  a=[list(map(int,r.split())) for r in f.read_text().splitlines()]
  s+=block(len(a),len(a[0])-1,max(map(max,a)),a)
 Path('deliverable/lean/Rulers.lean').write_text(s+'\nend Rulers\n')
if __name__=='__main__':
 write([next(Path('good').glob('20-7-728*14'))])
