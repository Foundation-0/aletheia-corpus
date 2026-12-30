import csv, json
from pathlib import Path
w=Path('../../door31_qldpc_challenge_records')
u=w/'upstream_qldpc_challenge'
board=[]
for src in ['board','pending']:
 for r in csv.DictReader((Path('../audit/initial')/f'{src}.csv').open()):
  if r['type']!='CSS':continue
  for i in 'nkdw':r[i]=int(r[i])
  r['l']=['single','bilayer','unrestricted'].index(r['class'])
  board.append(r)
if __name__=='__main__':
 for wt in [5,6,7]:
  for d in range(4,11):
   for l in [2,0]:
    top=0;s=[]
    for r in sorted(board,key=lambda r:(r['n'],-r['k'])):
     if r['w']>wt or r['d']<d or r['k']<=top or r['n']>160 or r['l']>l:continue
     top=r['k'];s.append(r['slug']+'!?'[r['cycles']==''])
    print(wt,d,l,*s)
