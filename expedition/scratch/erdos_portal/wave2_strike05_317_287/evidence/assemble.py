import json,sys
from pathlib import Path
def load(*files):
 result={}
 for name in files:
    for row in open(name):
        if 'FAIL' not in row:
            i,q,e,t=map(int,row.split())
            result[i]=[q,e]
 return result
a=load('newer','replace.log')
b=load('middle','ahead')
print(len(a),len(b))
out={'two':json.load(open('small_chain.json')),'powers':[]}
h=out['two'][-1][-1]
def insert(pair):
 global h
 q,e=pair
 x=q**e
 if not 137<q<10**14: print('range',q)
 if 2*x>h: print('gap',q,e,2*x*1000//h)
 if 27*x//5<=h:return
 out['powers'].append(pair)
 h=27*x//5
for pair in json.load(open('short.json')):insert(pair)
for i in range(2503): 
 if i in b:insert(b[i])
for i in range(1,181):insert(a[i])
print(h,len(out['powers']))
if len(b)==2503 and len(a)==180 and len(sys.argv)>1:
 parts=[]
 for key,rows in out.items():
    lines=',\n'.join('    '+json.dumps(row) for row in rows)
    parts.append('  "'+key+'": [\n'+lines+'\n  ]')
 Path(sys.argv[1]).write_text('{\n'+',\n'.join(parts)+'\n}\n')
