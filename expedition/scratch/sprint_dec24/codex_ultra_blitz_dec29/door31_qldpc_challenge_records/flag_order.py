"""Proper edge colourings from repeated perfect matchings in a regular completion."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linear_sum_assignment

def colour(rows,n,offset):
    adj=np.zeros((n,n),dtype=int)
    for i,row in enumerate(rows):
        adj[i,row]=1
    orig=adj.copy()
    unmatched=np.repeat(np.arange(n),5-adj.sum(axis=1))
    for i,j in zip(unmatched,np.repeat(np.arange(n),5-adj.sum(axis=0)),strict=True):
        adj[i,j]+=1
    slots=[]
    for _ in range(5):
        left,right=linear_sum_assignment((adj==0).astype(int))
        if not adj[left,right].all():
            raise ValueError('incomplete matching')
        adj[left,right]-=1
        slots.append([[int(i)+offset,int(j)] for i,j in zip(left,right) if orig[i,j]])
        orig[left,right]=0
    return slots

p=Path('weight5/76-13-5.json')
doc=json.loads(p.read_text())
doc['schedule']=colour(doc['X'],76,0)+colour(doc['Z'],76,len(doc['X']))
doc['flags']=True
print('data CNOTs',list(map(len,doc['schedule'])))
q=Path('inputs/76-13-5.json')
q.write_text(json.dumps(doc,indent=1)+'\n')
