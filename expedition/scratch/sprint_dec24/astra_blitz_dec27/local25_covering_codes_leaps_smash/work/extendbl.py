from pathlib import Path
import json,re
d=Path('../deliverable')
p=d/'evidence/baselines.json'
js=json.loads(p.read_text())
r=[]
for x in (d/'data/uniform.tsv').read_text().splitlines()[1:]:
 q,n,R,lo,hi=map(int,x.split()[:5])
 proof=next(s for s in open("hh.txt") if f'K{q} ({n}, {R})' in s and str(lo) in s and str(hi) in s)
 if not re.search(fr'\b{lo}[–-]{hi}\b',open('6-21.txt').read()):raise ValueError(proof)
 r.append([q,n,R,lo,hi])
js['uniform']={'url':'https://old.sztaki.hu/~keri/codes/6-21_tables.pdf','fetched':'2026-12-27','corroboration':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r133/pdf/','location':'Haas, Halupczok and Schlage-Puchta, Tables 5 to 14. Use Table q minus 2. All lower entries have key m in the tables of Kéri.','order':['q','n','R','lower','upper'],'intervals':r}
js['other_upper_reports']={'note':'Table endpoints are preserved for comparison. Later upper bounds seen for the same cells are outside the lower-bound claims.','K7(9,4)':{'Marosi Table 1':1475,'Patzdorf abstract':1137},'K8(10,5)':{'Marosi Table 1':1883},'K9(10,5)':{'Marosi Table 1':3393,'Hashimoto':3382}}
js['mixed_screen']={'classical':'https://pure.tue.nl/ws/files/1995874/353803.pdf#page=113','location':'Chapter 6, Theorem 5, printed page 105. Evaluated for all 260 open intervals. The classical column is a recalculation, including lengths outside the original numerical table.','columns':'For each selected mixed row, data/mixed.tsv gives both endpoints above and the recalculated comparison.'}
s=json.dumps(js,indent=2,ensure_ascii=False)
s=re.sub(r'\[\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',r'[\1, \2, \3, \4, \5]',s)
p.write_text(s+'\n')
