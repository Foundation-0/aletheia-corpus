import runpy,json
from pathlib import Path
d=runpy.run_path('verify_fs01_q21_forcing.py')
want=json.loads(Path('../corpus_recursion_4m/CORPUS_RECURSION_4M_CERT.json').read_text())['parts']['C_q21_extended']
rows=[]
for row in want['sweep']+want['center']:
 p=row['p']
 m=row.get('m',0)
 s=row.get('s',3)
 r=row['max_r']
 cap=3*r+4
 vals=[d['residue'](p**k,s,m,p,cap) if m else (-1)**(p**k)*d['comb'](2*p**k,p**k)%p**cap for k in range(r+1)]
 seq=d['filters'](vals,p,0,cap)
 orders=[[d['order_at'](v,p,cap) for v in a] for a in seq]
 if m:
  d['require'](orders[2][4:]==row['v_Q21_r4_on'],row)
 else:
  d['require'](orders[0][1:]==row['v_Delta_r'],row)
 rows.append(dict(source=row,cap=cap,values=vals,orders=orders))
 print(row,orders,flush=True)
Path('extended_replay.json').write_text(json.dumps(rows,indent=2,sort_keys=True)+'\n')
